import Halves

namespace DecisionTree

variable {I C : Type}

def Each (c : I → C) (xs : List I) (y : I → Bool) :=
  ∀ j ∈ xs, ∃ i ∈ xs, c i = c j ∧ y i = true

theorem erase_last [DecidableEq I] (c : I → C) (xs : List I) (once : xs.Nodup) (i : I) :
    ∃ b : Bool, ∀ y : I → Bool, y i = b → (Each c xs y ↔ Each c (xs.erase i) y) := by
  classical
  let R := ∃ j ∈ xs.erase i, c j = c i
  refine ⟨decide (¬ R),?_⟩
  intro y hi
  constructor
  · intro h j mem
    obtain ⟨l,present,same,hit⟩ := h j (List.mem_of_mem_erase mem)
    have diff : l ≠ i := by
      intro eq
      subst l
      have no := of_decide_eq_true (hi.symm.trans hit)
      exact no ⟨j,mem,same.symm⟩
    exact ⟨l,once.mem_erase_iff.mpr ⟨diff,present⟩,same,hit⟩
  · intro h j mem
    by_cases eq : j = i
    · subst j
      by_cases has : R
      · obtain ⟨l,present,same⟩ := has
        obtain ⟨k,good,ek,hit⟩ := h l present
        exact ⟨k,List.mem_of_mem_erase good,ek.trans same,hit⟩
      · exact ⟨i,mem,rfl,hi.trans (decide_eq_true has)⟩
    · obtain ⟨k,good,ek,hit⟩ := h j (once.mem_erase_iff.mpr ⟨eq,mem⟩)
      exact ⟨k,List.mem_of_mem_erase good,ek,hit⟩

theorem evasive {g : (I → Bool) → Bool → Prop} {S : (I → Bool) → Prop}
    {k : Nat} {p : I → Nat} (h : Can (whole p) g S k)
    (c : I → C) (xs : List I) (once : xs.Nodup) (fixed : I → Bool)
    (arena : ∀ y, (∀ i, i ∉ xs → y i = fixed i) → S y)
    (correct : ∀ y, (∀ i, i ∉ xs → y i = fixed i) → ∀ b, g y b → (b = true ↔ Each c xs y)) :
    (xs.map p).sum ≤ k := by
  classical
  induction h generalizing xs fixed with
  | done a ok =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons i xs =>
      let ys := i :: xs
      let pick := fun (b : Bool) (j : I) => if j ∈ ys then b else fixed j
      have judge (b : Bool) : a = true ↔ Each c ys (pick b) := by
        have same (j : I) (no : j ∉ ys) : pick b j = fixed j := by simp [pick,no]
        exact correct _ same _ (ok _ (arena _ same))
      have yes := (judge true).mpr fun j mem => ⟨j,mem,rfl,by simp [pick,mem]⟩
      obtain ⟨j,hj,_,bad⟩ := (judge false).mp yes i List.mem_cons_self
      simp [pick,hj] at bad
  | @ask S k i pay rest ih =>
    change p i ≤ k at pay
    by_cases mem : i ∈ xs
    · obtain ⟨b,hb⟩ := erase_last c xs once i
      have reduce (y : I → Bool) (agree : ∀ j, j ∉ xs.erase i → y j = put fixed i b j) :
          (∀ j, j ∉ xs → y j = fixed j) ∧ y i = b := by
        refine ⟨?_,by simpa using agree i once.not_mem_erase⟩
        intro j no
        have diff : j ≠ i := fun eq => no (eq.symm ▸ mem)
        exact (agree j (fun h => no (List.mem_of_mem_erase h))).trans (elsewhere _ _ diff)
      have child := ih b (xs.erase i) (once.erase _) (put fixed i b)
        (fun y e => ⟨arena y (reduce y e).1,(reduce y e).2⟩)
        (fun y e a h => (correct y (reduce y e).1 a h).trans (hb y (reduce y e).2))
      change _ ≤ k - p i at child
      rw [((List.perm_cons_erase mem).map p).sum_nat,List.map_cons,List.sum_cons]
      omega
    · exact Nat.le_trans (ih (fixed i) _ once fixed
        (fun y e => ⟨arena y e,e i mem⟩) correct) (Nat.sub_le _ _)

end DecisionTree
