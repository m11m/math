import Std

namespace DecisionTree

structure Lab (X Q O : Type) where
  read : Q → X → O
  price : Q → Nat

variable {X Q O A Y I B : Type}

inductive Can (m : Lab X Q O) (goal : X → A → Prop) : (X → Prop) → Nat → Prop
  | done {S n} (a : A) (ok : ∀ x, S x → goal x a) : Can m goal S n
  | ask {S n} (q : Q) (pay : m.price q ≤ n)
      (rest : ∀ o, Can m goal (fun x => S x ∧ m.read q x = o) (n - m.price q)) :
      Can m goal S n

abbrev Wins (m : Lab X Q O) (g : X → A → Prop) (n : Nat) := Can m g (fun _ => True) n

variable {m : Lab X Q O} {g : X → A → Prop} {S : X → Prop} {k : Nat}

theorem Can.restrict (h : Can m g S k) {T : X → Prop} {n : Nat}
    (sub : ∀ x, T x → S x) (time : k ≤ n) : Can m g T n := by
  induction h generalizing T n with
  | done a ok => exact .done a fun x hx => ok x (sub x hx)
  | ask q pay _ ih =>
    exact .ask q (Nat.le_trans pay time) fun o =>
      ih o (fun x hx => ⟨sub x hx.1,hx.2⟩) (Nat.sub_le_sub_right time _)

theorem Can.weaker (h : Can m g S k) {g' : X → A → Prop}
    (sub : ∀ x, S x → ∀ a, g x a → g' x a) : Can m g' S k := by
  induction h with
  | done a ok => exact .done a fun x hx => sub x hx a (ok x hx)
  | ask q pay _ ih => exact .ask q pay fun o => ih o fun x hx => sub x hx.1

theorem Can.map (h : Can m g S k) (f : A → B) (g' : X → B → Prop)
    (sub : ∀ x a, g x a → g' x (f a)) : Can m g' S k := by
  induction h with
  | done a ok => exact .done (f a) fun x hx => sub x a (ok x hx)
  | ask q pay _ ih => exact .ask q pay ih

def returns (f : X → A) (x : X) (a : A) := f x = a

theorem Can.select (h : Can m g S k) :
    ∃ f : X → A, Can m (returns f) S k ∧ ∀ x, S x → g x (f x) := by
  induction h with
  | done a ok => exact ⟨fun _ => a,.done a (fun _ _ => rfl),ok⟩
  | @ask S k q pay rest ih =>
    obtain ⟨f,plan⟩ := Classical.axiomOfChoice ih
    refine ⟨fun x => f (m.read q x) x,.ask q pay ?_,fun x hx => (plan _).2 x ⟨hx,rfl⟩⟩
    intro o
    exact (plan o).1.weaker fun x hx a eq => by
      simp only [returns,hx.2]
      exact eq

theorem Can.bind {f : X → A} (h : Can m (returns f) S k)
    {goal : X → B → Prop} {n : Nat}
    (after : ∀ a, Can m goal (fun x => S x ∧ f x = a) n) :
    Can m goal S (k+n) := by
  induction h with
  | done a ok => exact (after a).restrict (fun x hx => ⟨hx,ok x hx⟩) (by omega)
  | @ask S k q pay _ ih =>
    apply Can.ask q (by omega)
    intro o
    exact (ih o (fun a => (after a).restrict
      (fun x h => ⟨h.1.1,h.2⟩) (Nat.le_refl _))).restrict (fun _ h => h) (by omega)

def block (E : I → Lab X Q O) : Lab (I → X) (I × Q) O where
  read u x := (E u.1).read u.2 (x u.1)
  price u := (E u.1).price u.2

def whole (p : I → Nat) : Lab (I → Y) I Y where
  read i y := y i
  price := p

def attach (F : I → X → Y → Prop) (G : (I → Y) → A → Prop) (x : I → X) (a : A) :=
  ∃ y, (∀ i, F i (x i) (y i)) ∧ G y a

theorem lift {E : I → Lab X Q O} {i : I} (h : Can (E i) g S k) :
    Can (block E) (fun x => g (x i)) (fun x => S (x i)) k := by
  induction h with
  | done a ok => exact .done a fun x hx => ok _ hx
  | ask q pay _ ih => exact .ask (i,q) pay ih

theorem splice {E : I → Lab X Q O} {p : I → Nat} {f : I → X → Y}
    (inside : ∀ i, Wins (E i) (returns (f i)) (p i))
    {G : (I → Y) → A → Prop} {T : (I → Y) → Prop} (h : Can (whole p) G T k) :
    Can (block E) (fun x => G fun i => f i (x i)) (fun x => T fun i => f i (x i)) k := by
  induction h with
  | done a ok => exact .done a fun _ hx => ok _ hx
  | @ask S k i pay _ ih =>
    change p i ≤ k at pay
    have first : Can (block E) (returns (fun x => f i (x i)))
        (fun x => S fun j => f j (x j)) (p i) :=
      (lift (inside i)).restrict (fun _ _ => trivial) (Nat.le_refl _)
    have charge := Nat.add_sub_of_le pay
    exact charge ▸ first.bind (n := k-p i) ih

theorem upper {E : I → Lab X Q O} {p : I → Nat} {F : I → X → Y → Prop}
    (inside : ∀ i, Wins (E i) (F i) (p i)) {G : (I → Y) → A → Prop}
    (h : Wins (whole p) G k) : Wins (block E) (attach F G) k := by
  obtain ⟨f,choose⟩ := Classical.axiomOfChoice (fun i => (inside i).select)
  exact (splice (fun i => (choose i).1) h).weaker fun x _ a ok =>
    ⟨fun i => f i (x i),fun i => (choose i).2 _ trivial,ok⟩

end DecisionTree
