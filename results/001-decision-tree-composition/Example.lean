import Agreement

namespace DecisionTree.Example

def test : Lab (Option Bool) Unit (Option Bool) where
  read _ x := x
  price _ := 1

def allow (x : Option Bool) (b : Bool) := x = none ∨ x = some b

theorem bit : Band test allow 1 1 where
  feasible x := by cases x with
    | none => exact ⟨false,.inl rfl⟩
    | some b => exact ⟨b,.inr rfl⟩
  exposed b := ⟨some b,fun a e => by simp [allow] at e; exact e.symm⟩
  enough := by
    apply Can.ask () (Nat.le_refl _)
    intro o
    apply Can.done (o.getD false)
    rintro x ⟨_,rfl⟩
    cases x <;> simp [test,allow]
  delay n small win := by
    cases win with
    | done a ok =>
      obtain ⟨b,valid,diff⟩ := ok (some a) trivial
      simp [allow] at valid
      exact diff valid.symm
    | ask q pay => change 1 ≤ n at pay; omega

theorem one {I : Type} (i : I) (k : Nat) :
    Wins (whole (fun _ : I => 1)) (promised (diagonal false true)) k ↔ 1 ≤ k := by
  refine ⟨?_,fun fits =>
    (diagonal_buy i false true 1).restrict (fun _ _ => trivial) fits⟩
  intro can
  cases can with
  | ask q pay => exact pay
  | done a ok =>
    have bad := ok (fun _ => !a) trivial
      ⟨!a,by cases a <;> simp,fun _ => rfl⟩
    have := bad.2 i
    cases a <;> contradiction

theorem scan {I : Type} (xs : List I) (S : (I → Option Bool) → Prop)
    (closed : ∀ x, S x → ∀ i, i ∉ xs → x i = none) :
    Can (block (fun _ : I => test)) (consensus allow false true) S xs.length := by
  induction xs generalizing S with
  | nil =>
    apply Can.done false
    exact fun x hx _ =>
      ⟨fun _ => false,fun i => .inl (closed x hx i (by simp)),.inl rfl,fun _ => rfl⟩
  | cons i xs ih =>
    apply Can.ask (i,()) (by change 1 ≤ _; simp)
    intro o
    change Can _ _ (fun x => S x ∧ x i = o) (xs.length + 1 - 1)
    rw [Nat.add_sub_cancel]
    cases o with
    | none =>
      apply ih
      rintro x ⟨ok,ans⟩ j no
      by_cases same : j = i
      · exact same.symm ▸ ans
      · exact closed x ok j (by simp [same,no])
    | some b =>
      apply Can.done b
      rintro x ⟨_,ans⟩ ⟨a,y,vy,valid,eq⟩
      have h := vy i
      simp [allow,ans] at h
      exact (h.trans (eq i)).symm ▸ ⟨y,vy,valid,eq⟩

theorem many (n k : Nat) (pos : 0 < n) :
    Wins (block (fun _ : Fin n => test)) (consensus allow false true) k ↔ n ≤ k := by
  constructor
  · intro win
    have h := diagonal_delay bit.feasible (by decide : false ≠ true)
      (.inl (rfl : (none : Option Bool) = none)) (.inl rfl) (d := 1)
      (fun _ => Nat.le_refl _) (by decide : 0 < 1) bit.delay
      win (List.finRange n) (List.nodup_finRange _) (by
        intro e
        have := congrArg List.length e
        simp at this
        omega) (fun _ _ => trivial)
    simp at h
    omega
  · intro fits
    apply (scan (List.finRange n) (fun _ => True)
      (fun _ _ i no => (no (List.mem_finRange i)).elim)).restrict (fun _ _ => trivial)
    simpa using fits

end DecisionTree.Example
