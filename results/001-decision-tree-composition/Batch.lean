import Verdict

namespace DecisionTree

variable {X Q O I : Type} {m : Lab X Q O} {f : X → Bool → Prop}

def Batch (m : Lab X Q O) (f : X → Bool → Prop) (qs : I → List Q) :=
  ∀ x : I → X, ∃ a, ∀ y, (∀ i, ∀ q ∈ qs i, m.read q (x i) = m.read q (y i)) →
    promised (shared (fun _ => f)) y a

def receipt (qs : I → List Q) (xs : List I) :=
  (xs.map fun i => (qs i).length).sum

theorem ask_all {qs : I → List Q} (s : Split m f) (safe : Batch m f qs) (i : I) :
    1 ≤ (qs i).length := by
  classical
  apply Nat.le_of_not_gt
  intro no
  have blank := List.length_eq_zero_iff.mp (show (qs i).length = 0 by omega)
  obtain ⟨w,_,free,_⟩ := s.hide false s.first
  obtain ⟨a,ok⟩ := safe (fun _ => w)
  obtain ⟨_,v,_,bad,_⟩ := s.hide a s.first
  let y := put (fun _ => w) i v
  have same : ∀ j, ∀ q ∈ qs j, m.read q w = m.read q (y j) := by
    intro j q mem
    by_cases e : j = i
    · simp [e,blank] at mem
    · simp [y,e]
  have fit : Dom (shared (fun _ => f)) y := by
    refine ⟨s.choose (m.read s.first v),?_⟩
    exact fun j => by
      by_cases e : j = i
      · simpa [y,e] using s.safe v
      · simpa [y,e] using free (s.choose (m.read s.first v))
  exact bad (by simpa [y] using ok y same fit i)

theorem at_most_one {qs : I → List Q} (s : Split m f) (safe : Batch m f qs)
    (i j : I) (first : (qs i).length = 1) (second : (qs j).length = 1) : i = j := by
  classical
  apply Classical.byContradiction
  intro ne
  obtain ⟨l,li⟩ := List.length_eq_one_iff.mp first
  obtain ⟨r,rj⟩ := List.length_eq_one_iff.mp second
  obtain ⟨u,v,good,bad,eq⟩ := s.hide false l
  obtain ⟨w,t,yes,no,same⟩ := s.hide true r
  let x (k : I) := if k = i then u else w
  have free (k : I) (a : Bool) : f (x k) a := by unfold x; split <;> first | apply good | apply yes
  obtain ⟨a,ok⟩ := safe x
  have rule (k : I) (y : X) (agree : ∀ q ∈ qs k, m.read q (x k) = m.read q y) : f y a := by
    have fit : Dom (shared (fun _ => f)) (put x k y) := by
      refine ⟨s.choose (m.read s.first y),?_⟩
      intro h
      by_cases e : h = k
      · simpa [e] using s.safe y
      · simpa [e] using free h (s.choose (m.read s.first y))
    have indist (h : I) (q : Q) (mem : q ∈ qs h) :
        m.read q (x h) = m.read q (put x k y h) := by
      by_cases e : h = k
      · subst h; simpa using agree q mem
      · simp [e]
    simpa using ok _ indist fit k
  cases a with
  | false => exact bad (rule i v (by simp [li,x,eq]))
  | true => exact no (rule j t (by simp [rj,x,Ne.symm ne,same]))

theorem receipt_bound {qs : I → List Q} (xs : List I)
    (enough : ∀ i ∈ xs, 2 ≤ (qs i).length) : 2 * xs.length ≤ receipt qs xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp enough
    have := ih rest
    simp only [receipt,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem batch_lower (s : Split m f) {qs : I → List Q} (safe : Batch m f qs)
    (xs : List I) (clean : xs.Nodup) : 2*xs.length-1 ≤ receipt qs xs := by
  classical
  by_cases short : ∃ i ∈ xs, (qs i).length = 1
  · obtain ⟨i,mem,low⟩ := short
    have rest : ∀ j ∈ xs.erase i, 2 ≤ (qs j).length := by
      intro j h
      have ge := ask_all s safe j
      have neq : (qs j).length ≠ 1 := fun cheap =>
        clean.not_mem_erase ((at_most_one s safe j i cheap low) ▸ h)
      omega
    have bound := receipt_bound (xs.erase i) rest
    unfold receipt at *
    rw [((List.perm_cons_erase mem).map _).sum_nat,List.map_cons,List.sum_cons]
    rw [List.length_erase_of_mem mem] at bound
    omega
  · apply Nat.le_trans (Nat.sub_le _ _) (receipt_bound xs ?_)
    intro j mem
    have ge := ask_all s safe j
    have neq : (qs j).length ≠ 1 := fun eq => short ⟨j,mem,eq⟩
    omega

theorem duplicate_bill (qs : I → List Q) (xs : List I)
    (two : ∀ i ∈ xs, (qs i).length = 2) :
    receipt qs xs = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp two
    have := ih rest
    simp only [receipt,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem batch_upper (s : Split m f) (q : Q) (next : ∀ a, s.next a = q)
    (xs : List I) (once : xs.Nodup) (i : I) (mem : i ∈ xs) :
    ∃ qs, Batch m f qs ∧ receipt qs xs = 2*xs.length-1 := by
  classical
  let qs (j : I) := if j = i then [s.first] else [s.first,q]
  refine ⟨qs,?_,?_⟩
  · intro x
    let a := s.choose (m.read s.first (x i))
    have test (y : I → X) (eq : ∀ j, ∀ r ∈ qs j, m.read r (x j) = m.read r (y j))
        (j : I) : f (x j) a ↔ f (y j) a := by
      have e := eq j s.first (by unfold qs; split <;> simp)
      by_cases hit : s.choose (m.read s.first (x j)) = a
      · exact iff_of_true (hit ▸ s.safe (x j)) ((e ▸ hit) ▸ s.safe (y j))
      · have diff : j ≠ i := fun same => hit (by rw [same])
        have miss : s.choose (m.read s.first (y j)) ≠ a := e ▸ hit
        rw [s.check _ _ hit,s.check _ _ miss,next,eq j q (by simp [qs,diff])]
    by_cases pass : ∀ j, f (x j) a
    · exact ⟨a,fun y eq _ j => (test y eq j).mp (pass j)⟩
    · refine ⟨!a,?_⟩
      rintro y eq ⟨b,safe⟩
      have notSame : b ≠ a := fun k => pass fun j => (test y eq j).mpr (k ▸ safe j)
      have other : b = !a := by cases b <;> cases e : a <;> simp_all
      exact other ▸ safe
  · have rest : receipt qs (xs.erase i) = 2*(xs.erase i).length :=
      duplicate_bill _ _ fun j h => by simp [qs,(once.mem_erase_iff.mp h).1]
    have single : (qs i).length = 1 := by simp [qs]
    unfold receipt at *
    rw [((List.perm_cons_erase mem).map _).sum_nat,List.map_cons,List.sum_cons,rest,
      List.length_erase_of_mem mem,single]
    have pos := List.length_pos_of_mem mem
    omega

end DecisionTree
