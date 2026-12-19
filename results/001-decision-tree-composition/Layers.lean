import Price

namespace DecisionTree

variable {X Y Q O I A : Type} {E : I → Lab X Q O}
    {F : I → X → Y → Prop} {p : I → Nat}

theorem exposure [Nonempty Y] (feasible : ∀ i x, ∃ y, F i x y) (safe : Floor E F p) :
    ∀ i, Exposed (F i) := by
  classical
  intro i y
  apply Classical.byContradiction
  intro lost
  let G := fun v : I → Y => fun _ : Unit => v i ≠ y
  have cheap : Wins (block E) (attach F G) 0 := by
    apply Can.done ()
    intro x _
    have choice : exclude (F i) (x i) y := by
      exact Classical.byContradiction fun none =>
        lost ⟨x i,fun u hu => Classical.byContradiction fun ne => none ⟨u,hu,ne⟩⟩
    obtain ⟨z,good,diff⟩ := choice
    obtain ⟨v,works⟩ := Classical.axiomOfChoice fun j => feasible j (x j)
    refine ⟨put v i z,?_,by simpa [G] using diff⟩
    intro j
    by_cases eq : j = i
    · subst j; simpa using good
    · simpa [eq] using works j
  have h := safe Unit G 0 cheap
  suffices ∀ {T n}, Can (whole p) G T n → T (fun _ => y) → False from this h trivial
  intro T n win
  induction win with
  | done a ok => exact fun hx => ok _ hx rfl
  | ask _ _ _ ih => exact fun hx => ih y ⟨hx,rfl⟩

structure Band (m : Lab X Q O) (f : X → Y → Prop) (l u : Nat) : Prop where
  feasible : ∀ x, ∃ y, f x y
  exposed : Exposed f
  enough : Wins m f u
  delay : ∀ n, n < l → ¬ Wins m (exclude f) n

theorem complete [Nonempty X] [Nonempty Y] (feasible : ∀ i x, ∃ y, F i x y)
    (lo hi : I → Nat) :
    Floor E F lo ∧ Ceiling E F hi ↔ ∀ i, Band (E i) (F i) (lo i) (hi i) := by
  rw [least_ceiling]
  constructor
  · rintro ⟨bottom,top⟩ i
    have witness := exposure feasible bottom
    exact ⟨feasible i,witness i,top i,(greatest_floor feasible witness).mp bottom i⟩
  · intro bands
    exact ⟨lower (fun i => (bands i).exposed) (fun i => (bands i).delay),
      fun i => (bands i).enough⟩

theorem nest {G : (I → Y) → A → Prop} {lo hi : I → Nat} {l u : Nat}
    (inner : ∀ i, Band (E i) (F i) (lo i) (hi i))
    (feasible : ∀ v, ∃ a, G v a) (exposed : Exposed G)
    (enough : Wins (whole hi) G u)
    (delay : ∀ n, n < l → ¬ Wins (whole lo) (exclude G) n) :
    Band (block E) (attach F G) l u where
  feasible x := by
    obtain ⟨v,choice⟩ := Classical.axiomOfChoice fun i => (inner i).feasible (x i)
    obtain ⟨a,ok⟩ := feasible v
    exact ⟨a,v,choice,ok⟩
  exposed a := by
    obtain ⟨v,force⟩ := exposed a
    obtain ⟨x,lock⟩ := Classical.axiomOfChoice fun i => (inner i).exposed (v i)
    refine ⟨x,?_⟩
    rintro b ⟨w,valid,good⟩
    have same : w = v := funext fun i => lock i _ (valid i)
    exact force b (same ▸ good)
  enough := upper (fun i => (inner i).enough) enough
  delay n short win := by
    apply delay n short
    apply lower (fun i => (inner i).exposed) (fun i => (inner i).delay) _ _ _
    apply win.weaker
    rintro x _ a ⟨b,⟨v,good,ok⟩,ne⟩
    exact ⟨v,good,b,ok,ne⟩

theorem scale {T : (I → Y) → Prop} {G : (I → Y) → A → Prop} {k : Nat}
    (h : Can (whole (fun _ => 1)) G T k) (c : Nat) :
    Can (whole (fun _ => c)) G T (k*c) := by
  induction h with
  | done a ok => exact .done a ok
  | @ask S k i pay _ ih =>
    change 1 ≤ k at pay
    apply Can.ask i (Nat.le_mul_of_pos_left c pay)
    intro o
    simpa [whole,Nat.sub_mul] using ih o

theorem compress {T : (I → Y) → Prop} {G : (I → Y) → A → Prop} {k c : Nat}
    (h : Can (whole (fun _ => c)) G T k) (n : Nat) (fits : k < (n+1)*c) :
    Can (whole (fun _ => 1)) G T n := by
  induction h generalizing n with
  | done a ok => exact .done a ok
  | @ask S k i pay _ ih =>
    change c ≤ k at pay
    cases n with
    | zero => simp at fits; omega
    | succ n =>
      apply Can.ask i (Nat.succ_pos n)
      intro o
      rw [Nat.succ_mul] at fits
      exact ih o n (by change k - c < _; omega)

def Input (I Y : Type) : Nat → Type
  | 0 => Y
  | k+1 => I → Input I Y k

def Port (I : Type) : Nat → Type
  | 0 => Unit
  | k+1 => I × Port I k

def tree (I Y : Type) : (k : Nat) → Lab (Input I Y k) (Port I k) Y
  | 0 => { read := fun _ x => x, price := fun _ => 1 }
  | k+1 => block (fun _ : I => tree I Y k)

def power (f : (I → Y) → Y → Prop) : (k : Nat) → Input I Y k → Y → Prop
  | 0 => fun y a => y = a
  | k+1 => attach (fun _ : I => power f k) f

theorem powers {f : (I → Y) → Y → Prop} {l u : Nat}
    (base : Band (whole (fun _ => 1)) f l u) (k : Nat) :
    Band (tree I Y k) (power f k) (l^k) (u^k) := by
  induction k with
  | zero =>
    refine ⟨fun x => ⟨x,rfl⟩,fun y => ⟨y,fun _ eq => Eq.symm eq⟩,
      .ask () (Nat.le_refl _) fun o => .done o fun _ h => h.2,?_⟩
    intro n short wins
    cases wins with
    | done a ok =>
      obtain ⟨b,same,ne⟩ := ok a trivial
      exact ne (Eq.symm same)
    | ask q pay =>
      change 1 ≤ n at pay
      simp at short
      omega
  | succ k ih =>
    rw [Nat.pow_succ',Nat.pow_succ']
    refine nest (E := fun _ => tree I Y k) (F := fun _ => power f k)
      (G := f) (lo := fun _ => l^k) (hi := fun _ => u^k) (fun _ => ih)
      base.feasible base.exposed (scale base.enough _) ?_
    intro n short can
    cases l with
    | zero => simp at short
    | succ l => exact base.delay l (Nat.lt_succ_self _) (compress can l short)

end DecisionTree
