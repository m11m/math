import Vector

namespace DecisionTree

variable {X Q O I A Z B : Type} {E : I → Lab X Q O} {F : I → X → A → Prop}

def test (f : X → A → Prop) (a : A) (x : X) : Option A → Prop
  | none => f x a
  | some b => Forces f x b

structure Offer (m : Lab X Q O) (f : X → A → Prop) (cost : Z → A → Nat) where
  tag : X → Z
  base : Nat
  deposit : ∀ z a, base ≤ cost z a
  start : Wins m (returns tag) base
  finish : ∀ z a, Can m (test f a) (fun x => tag x = z) (cost z a - base)

theorem Can.thenDo {m : Lab X Q O} {g : X → A → Prop} {S : X → Prop}
    {k n : Nat} (plan : Can m g S k) {goal : X → B → Prop}
    (rest : ∀ a, Can m goal (fun x => S x ∧ g x a) n) : Can m goal S (k+n) := by
  obtain ⟨f,can,ok⟩ := plan.select
  exact can.bind fun a => (rest a).restrict
    (fun x hx => ⟨hx.1,hx.2 ▸ ok x hx.1⟩) (Nat.le_refl _)

theorem prepare [Nonempty Z] {tag : I → X → Z} {price : I → Nat}
    (first : ∀ i, Wins (E i) (returns (tag i)) (price i))
    (xs : List I) (once : xs.Nodup) {k : Nat} {T : (I → X) → Prop}
    {g : (I → X) → B → Prop}
    (thenDo : ∀ z : I → Z, Can (block E) g
      (fun x => T x ∧ ∀ i ∈ xs, tag i (x i) = z i) k) :
    Can (block E) g T ((xs.map price).sum + k) := by
  classical
  induction xs generalizing T with
  | nil =>
    exact (thenDo (fun _ => Classical.ofNonempty)).restrict
      (fun x hx => ⟨hx,by simp⟩) (by simp)
  | cons i xs ih =>
    obtain ⟨fresh,clean⟩ := List.nodup_cons.mp once
    rw [List.map_cons,List.sum_cons,Nat.add_assoc]
    have buy : Can (block E) (returns (fun x => tag i (x i))) T (price i) :=
      (lift (first i)).restrict (fun _ _ => trivial) (Nat.le_refl _)
    apply buy.bind
    intro b
    apply ih clean
    intro z
    apply (thenDo (put z i b)).restrict _ (Nat.le_refl _)
    rintro x ⟨⟨inside,ans⟩,later⟩
    refine ⟨inside,?_⟩
    intro j mem
    rcases List.mem_cons.mp mem with eq | old
    · subst j; simpa using ans
    · rw [elsewhere _ _ (show j ≠ i from fun eq => fresh (eq ▸ old))]
      exact later _ old

variable {cost : I → Z → A → Nat} (quotes : ∀ i, Offer (E i) (F i) (cost i))

def totalCost (cost : I → Z → A → Nat) (xs : List I) (z : I → Z) (a : A) :=
  sumAt xs (fun i => cost i (z i)) a

theorem collect (xs : List I) (z : I → Z) (a : A) {S : (I → X) → Prop}
    (tags : ∀ x, S x → ∀ i ∈ xs, (quotes i).tag (x i) = z i)
    (covered : ∀ x, S x → ∀ i, i ∉ xs → F i (x i) a) :
    Can (block E) (promised (shared F)) S
      ((xs.map (fun i => cost i (z i) a - (quotes i).base)).sum) := by
  classical
  induction xs generalizing S with
  | nil => exact .done a fun x hx _ i => covered x hx i (by simp)
  | cons i xs ih =>
    have buy := lift (E := E) (i := i) ((quotes i).finish (z i) a)
    apply (buy.restrict (T := S) (fun x hx => tags x hx i List.mem_cons_self)
      (Nat.le_refl _)).thenDo
    intro o
    cases o with
    | none =>
      refine ih (fun x hx j h => tags x hx.1 j (List.mem_cons_of_mem _ h)) ?_
      rintro x ⟨old,valid⟩ j no
      by_cases same : j = i
      · subst j; exact valid
      · exact covered x old j (by simp [same,no])
    | some b =>
      apply Can.done b
      rintro x ⟨_,only⟩ ⟨c,valid⟩
      have eq : c = b := only _ (valid i)
      exact eq ▸ valid

theorem bill (xs : List I) (z : I → Z) (a : A) :
    (xs.map fun i => (quotes i).base).sum +
    (xs.map fun i => cost i (z i) a - (quotes i).base).sum = totalCost cost xs z a := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [totalCost,sumAt,List.map_cons,List.sum_cons] at *
    have := (quotes i).deposit (z i) a
    omega

include quotes in
theorem spend [Nonempty Z] (xs : List I) (once : xs.Nodup) (all : ∀ i, i ∈ xs)
    {k : Nat} (fits : ∀ z, ∃ a, totalCost cost xs z a ≤ k) :
    Wins (block E) (promised (shared F)) k := by
  classical
  let up := (xs.map fun i => (quotes i).base).sum
  have dep : up ≤ k := by
    let z := fun _ : I => (Classical.ofNonempty : Z)
    obtain ⟨a,le⟩ := fits z
    rw [← bill quotes] at le
    exact Nat.le_trans (Nat.le_add_right _ _) le
  suffices Wins (block E) (promised (shared F)) (up+(k-up)) from
    (Nat.add_sub_of_le dep) ▸ this
  apply prepare (fun i => (quotes i).start) xs once
  intro z
  obtain ⟨a,le⟩ := fits z
  rw [← bill quotes] at le
  apply (collect quotes xs z a (fun _ h => h.2)
    (fun _ _ i no => (no (all i)).elim)).restrict (fun _ h => h)
  unfold up
  omega

include quotes in
theorem price_game [Nonempty Z] (guard : ∀ i, Defence (E i) (F i))
    (resists : ∀ i z, (guard i).state (fun _ => True) (cost i z))
    (xs : List I) (once : xs.Nodup) (all : ∀ i, i ∈ xs) (k : Nat) :
    Wins (block E) (promised (shared F)) k ↔ ∀ z, ∃ a, totalCost cost xs z a ≤ k := by
  refine ⟨?_,spend quotes xs once all⟩
  intro plan z
  exact shared_bound guard plan xs once (fun _ _ => True) (fun i => cost i (z i))
    (fun _ _ => trivial) (fun i => resists i _)

end DecisionTree
