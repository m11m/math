import Promises

namespace DecisionTree

variable {X Q O I A : Type} {E : I → Lab X Q O} {F : I → X → A → Prop}

def shared (F : I → X → A → Prop) (x : I → X) (a : A) := ∀ i, F i (x i) a

theorem join (F : I → X → A → Prop) :
    attach F (fun y b => ∀ i, y i = b) = shared F := by
  funext x a
  apply propext
  exact ⟨fun ⟨_,legal,same⟩ i => same i ▸ legal i,fun h => ⟨fun _ => a,h,fun _ => rfl⟩⟩

structure Defence (m : Lab X Q O) (f : X → A → Prop) where
  state : (X → Prop) → (A → Nat) → Prop
  neutral : ∀ {S d}, state S d → ∃ x, S x ∧ ∀ a, f x a
  threat : ∀ {S d}, state S d → ∀ a, 0 < d a → ∃ x, S x ∧ Dom f x ∧ ¬ f x a
  keep : ∀ {S d}, state S d → ∀ q,
    ∃ o v, state (fun x => S x ∧ m.read q x = o) v ∧ ∀ a, d a ≤ m.price q + v a

def sumAt (xs : List I) (d : I → A → Nat) (a : A) := (xs.map (fun i => d i a)).sum

theorem sum_step [DecidableEq I] {d : I → A → Nat}
    {i : I} {v : A → Nat} {c : Nat} (le : ∀ a, d i a ≤ c + v a)
    (xs : List I) (once : xs.Nodup) (a : A) :
    sumAt xs d a ≤ c + sumAt xs (put d i v) a := by
  have same (ys : List I) (no : i ∉ ys) : sumAt ys (put d i v) a = sumAt ys d a := by
    unfold sumAt
    exact congrArg List.sum (List.map_congr_left fun j h => by
      simp [show j ≠ i from fun eq => no (eq ▸ h)])
  by_cases mem : i ∈ xs
  · have split (d : I → A → Nat) : sumAt xs d a = d i a + sumAt (xs.erase i) d a := by
      exact ((List.perm_cons_erase mem).map (fun j => d j a)).sum_nat
    rw [split,split (put d i v),here,same _ once.not_mem_erase]
    have := le a
    omega
  · rw [same _ mem]; omega

theorem shared_bound (guard : ∀ i, Defence (E i) (F i))
    {T : (I → X) → Prop} {k : Nat} (plan : Can (block E) (promised (shared F)) T k)
    (xs : List I) (once : xs.Nodup) (S : I → X → Prop) (d : I → A → Nat)
    (within : ∀ x, Box S x → T x)
    (state : ∀ i, (guard i).state (S i) (d i)) : ∃ a, sumAt xs d a ≤ k := by
  classical
  induction plan generalizing S d with
  | done a ok =>
    refine ⟨a,?_⟩
    obtain ⟨world,h⟩ := Classical.axiomOfChoice fun i => (guard i).neutral (state i)
    have free (i : I) : d i a = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨x,inside,⟨b,choice⟩,bad⟩ := (guard i).threat (state i) a pos
      have fit : Box S (put world i x) := by
        intro j
        by_cases eq : j = i
        · subst j; simpa using inside
        · simpa [eq] using (h j).1
      have legal : shared F (put world i x) b := by
        intro j
        by_cases eq : j = i
        · subst j; simpa using choice
        · simpa [eq] using (h j).2 b
      exact bad (by simpa using ok _ (within _ fit) ⟨b,legal⟩ i)
    suffices sumAt xs d a = 0 from this ▸ Nat.zero_le _
    clear once
    induction xs with
    | nil => rfl
    | cons i xs ih => simpa [sumAt,free] using ih
  | @ask T k u pay rest ih =>
    obtain ⟨i,q⟩ := u
    obtain ⟨o,v,next,le⟩ := (guard i).keep (state i) q
    let W := fun x => S i x ∧ (E i).read q x = o
    have newState (j : I) : (guard j).state (put S i W j) (put d i v j) := by
      by_cases eq : j = i
      · subst j; simpa using next
      · simpa [eq] using state j
    have sub (x : I → X) (ok : Box (put S i W) x) :
        T x ∧ (E i).read q (x i) = o := by
      have got : W (x i) := by simpa using ok i
      refine ⟨within x ?_,got.2⟩
      intro j
      by_cases eq : j = i
      · subst j; exact got.1
      · simpa [eq] using ok j
    obtain ⟨a,bound⟩ := ih o _ _ sub newState
    refine ⟨a,Nat.le_trans (sum_step (d := d) (i := i) le xs once a) ?_⟩
    change (E i).price q ≤ k at pay
    change _ ≤ k - (E i).price q at bound
    omega

end DecisionTree
