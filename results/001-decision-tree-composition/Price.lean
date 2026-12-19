import Delay

namespace DecisionTree

variable {X Y Q O I A : Type} {E : I → Lab X Q O}
    {F : I → X → Y → Prop} {p : I → Nat}

def Floor (E : I → Lab X Q O) (F : I → X → Y → Prop) (p : I → Nat) :=
  ∀ A : Type, ∀ G : (I → Y) → A → Prop, ∀ k,
    Wins (block E) (attach F G) k → Wins (whole p) G k

def Ceiling (E : I → Lab X Q O) (F : I → X → Y → Prop) (p : I → Nat) :=
  ∀ A : Type, ∀ G : (I → Y) → A → Prop, ∀ k,
    Wins (whole p) G k → Wins (block E) (attach F G) k

theorem lower (exposed : ∀ i, Exposed (F i))
    (price : ∀ i n, n < p i → ¬ Wins (E i) (exclude (F i)) n) :
    Floor E F p := by
  classical
  intro A G k can
  have initial (i : I) : Matched (E i) (F i) (p i) (fun _ => True) (fun _ => True) 0 :=
    .inl ⟨fun _ => trivial,fun y => by
      obtain ⟨x,h⟩ := exposed i y
      exact ⟨x,trivial,h⟩,fun n h => price i n h⟩
  have empty : Backed (fun _ : I => 0) 0 := by
    intro xs clean
    clear clean
    induction xs with
    | nil => simp
    | cons a xs ih => simpa using ih
  exact (charge can (fun _ _ => True) (fun _ _ => True) (fun _ => 0) 0
    (fun _ _ => trivial) initial empty).restrict (fun _ _ _ => trivial) (Nat.le_refl k)

theorem focus [DecidableEq I] {H : (I → X) → A → Prop} {S : (I → X) → Prop} {n : Nat}
    (h : Can (block E) H S n) (i : I) (fixed : I → X) :
    Can (E i) (fun x => H (put fixed i x)) (fun x => S (put fixed i x)) n := by
  induction h with
  | done a ok => exact .done a fun _ same => ok _ same
  | @ask S k u pay rest ih =>
    obtain ⟨j,q⟩ := u
    by_cases eq : j = i
    · subst j
      apply Can.ask q pay
      intro o
      exact (ih o).restrict (fun x hx => ⟨hx.1,by simpa [block] using hx.2⟩) (Nat.le_refl _)
    · exact (ih ((E j).read q (fixed j))).restrict
        (fun x hx => ⟨hx,by simp [block,eq]⟩) (Nat.sub_le _ _)

def identityAt (i : I) (y : I → Y) (a : Y) := y i = a
def avoidAt (i : I) (y : I → Y) (a : Y) := y i ≠ a

theorem avoid_cost [DecidableEq I] {i : I} {T : (I → Y) → Prop} {k : Nat}
    (v : I → Y) (h : Can (whole p) (avoidAt i) T k) (all : ∀ y, T (put v i y)) :
    p i ≤ k := by
  induction h with
  | done a ok => exact (ok _ (all a) (here _ _ _)).elim
  | ask j pay _ ih =>
    by_cases eq : j = i
    · subst j; exact pay
    · exact Nat.le_trans (ih (v j) fun y => ⟨all y,elsewhere _ _ eq⟩) (Nat.sub_le _ _)

theorem omit_at (feasible : ∀ i x, ∃ y, F i x y) {i : I} {k : Nat}
    (h : Wins (E i) (exclude (F i)) k) :
    Wins (block E) (attach F (avoidAt i)) k := by
  classical
  apply (lift h).weaker
  rintro x _ a ⟨b,ok,diff⟩
  obtain ⟨v,valid⟩ := Classical.axiomOfChoice fun j => feasible j (x j)
  refine ⟨put v i b,?_,by simpa [avoidAt] using diff⟩
  intro j
  by_cases eq : j = i
  · subst j; simpa using ok
  · simpa [eq] using valid j

theorem greatest_floor [Nonempty Y] (feasible : ∀ i x, ∃ y, F i x y)
    (exposed : ∀ i, Exposed (F i)) :
    Floor E F p ↔ ∀ i n, n < p i → ¬ Wins (E i) (exclude (F i)) n := by
  classical
  refine ⟨?_,lower exposed⟩
  intro universal i n cheap wins
  have h := universal Y (avoidAt i) n (omit_at feasible wins)
  exact (Nat.not_le.mpr cheap) (avoid_cost (fun _ => Classical.ofNonempty) h (fun _ => trivial))

theorem least_ceiling [Nonempty X] :
    Ceiling E F p ↔ ∀ i, Wins (E i) (F i) (p i) := by
  classical
  refine ⟨?_,fun h _ _ _ => upper h⟩
  intro universal i
  have ask : Wins (whole p) (identityAt (Y := Y) i) (p i) :=
    .ask i (Nat.le_refl _) fun o => .done o fun _ h => h.2
  have physical := universal Y (identityAt i) (p i) ask
  apply (focus physical i (fun _ => Classical.ofNonempty)).weaker
  rintro x _ a ⟨v,ok,eq⟩
  unfold identityAt at eq
  subst a
  simpa using ok i

theorem exact_price [Nonempty X] [Nonempty Y] (feasible : ∀ i x, ∃ y, F i x y)
    (exposed : ∀ i, Exposed (F i)) :
    (∀ A : Type, ∀ G : (I → Y) → A → Prop, ∀ k,
      Wins (block E) (attach F G) k ↔ Wins (whole p) G k) ↔
    (∀ i, Wins (E i) (F i) (p i)) ∧
    (∀ i n, n < p i → ¬ Wins (E i) (exclude (F i)) n) := by
  rw [← least_ceiling, ← greatest_floor feasible exposed]
  exact ⟨fun h => ⟨fun a g k => (h a g k).mpr,fun a g k => (h a g k).mp⟩,
    fun ⟨up,low⟩ a g k => ⟨low a g k,up a g k⟩⟩

end DecisionTree
