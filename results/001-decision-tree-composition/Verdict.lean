import Parts

namespace DecisionTree

variable {X Q O I A : Type} {m : Lab X Q O} {f : X → Bool → Prop}

def decideAll (f : X → Bool → Prop) (x : I → X) : Option Bool → Prop
  | some a => ∀ i, f (x i) a
  | none => ¬ ∃ a, ∀ i, f (x i) a

theorem Can.simulate {Y : Type} {e : Lab Y Q O} {g : X → A → Prop}
    {S : X → Prop} {k : Nat} (h : Can m g S k) (trans : Y → X)
    (price : e.price = m.price) (obs : ∀ q y, m.read q (trans y) = e.read q y) :
    Can e (fun y => g (trans y)) (fun y => S (trans y)) k := by
  induction h with
  | done a good => exact .done a fun _ h => good _ h
  | ask q pay _ ih =>
    apply Can.ask q (by rwa [price])
    intro o
    rw [price]
    exact (ih o).restrict (fun y h => ⟨h.1,(obs q y).trans h.2⟩) (Nat.le_refl _)

theorem cutoff (q₀ : Q) {b : X → Bool} (unit : ∀ q, m.price q = 1)
    (hide : ∀ q, ∃ x y, b x = false ∧ b y = true ∧ m.read q x = m.read q y)
    (n : Nat) (short : n < 2) (h : Wins m (exclude (returns b)) n) : False := by
  cases h with
  | done a ok =>
    obtain ⟨x,y,no,yes,_⟩ := hide q₀
    cases a
    · obtain ⟨c,eq,ne⟩ := ok x trivial
      exact ne ((Eq.symm eq).trans no)
    · obtain ⟨c,eq,ne⟩ := ok y trivial
      exact ne ((Eq.symm eq).trans yes)
  | ask q pay rest =>
    obtain ⟨x,y,no,yes,same⟩ := hide q
    cases rest (m.read q x) with
    | done a ok =>
      cases a
      · obtain ⟨c,eq,ne⟩ := ok x ⟨trivial,rfl⟩
        exact ne ((Eq.symm eq).trans no)
      · obtain ⟨c,eq,ne⟩ := ok y ⟨trivial,same.symm⟩
        exact ne ((Eq.symm eq).trans yes)
    | ask r paid => rw [unit,unit] at paid; omega

theorem Split.full_lower (s : Split m f) {k : Nat}
    (h : Wins (block (fun _ : I => m)) (decideAll f) k)
    (c : I → Bool) (onto : ∀ a, ∃ i, c i = a)
    (xs : List I) (once : xs.Nodup) (all : ∀ i, i ∈ xs) :
    (xs.map (fun _ => 2)).sum ≤ k := by
  classical
  obtain ⟨w,_,free,_⟩ := s.hide false s.first
  let keep := fun i x => if f x (!c i) then x else w
  have accepts (i : I) (x : X) : f (keep i x) (!c i) := by
    unfold keep; split
    · assumption
    · exact free _
  let env := fun i => (⟨fun q x => m.read q (keep i x),m.price⟩ : Lab X Q O)
  let bit := fun i x => decide (¬f (keep i x) (c i))
  have hide (i : I) (q : Q) :
      ∃ x y, bit i x = false ∧ bit i y = true ∧
      (env i).read q x = (env i).read q y := by
    obtain ⟨x,y,safe,bad,same⟩ := s.hide (c i) q
    have ky : f y (!c i) := by
      have h := s.safe y
      cases e : c i <;> cases a : s.choose (m.read s.first y) <;> simp_all
    exact ⟨x,y,by simp [bit,keep,safe],by simp [bit,keep,ky,bad],
      by simpa [env,keep,ky,safe] using same⟩
  have seen (i : I) : Exposed (returns (bit i)) := by
    obtain ⟨x,y,no,yes,_⟩ := hide i s.first
    rintro (_|_)
    · exact ⟨x,fun _ e => (Eq.symm e).trans no⟩
    · exact ⟨y,fun _ e => (Eq.symm e).trans yes⟩
  have low : Floor env (fun i => returns (bit i)) (fun _ => 2) :=
    lower seen (fun i => cutoff s.first s.price (hide i))
  let G := fun y : I → Bool => fun answer : Bool => answer = true ↔ Each c xs y
  have physical := h.simulate (e := block env) (fun x i => keep i (x i)) rfl (fun _ _ => rfl)
  have task : Wins (whole (fun _ : I => 2)) G k := by
    apply low
    apply physical.map Option.isNone
    intro x o valid
    refine ⟨fun i => bit i (x i),fun _ => rfl,?_⟩
    cases o with
    | some a =>
      obtain ⟨j,hj⟩ := onto a
      refine iff_of_false (by simp) ?_
      intro hit
      obtain ⟨i,_,eq,yes⟩ := hit j (all j)
      have non := of_decide_eq_true yes
      exact non ((eq.trans hj).symm ▸ valid i)
    | none =>
      refine iff_of_true rfl ?_
      intro j _
      apply Classical.byContradiction
      intro no
      apply valid
      refine ⟨c j,?_⟩
      intro i
      by_cases eq : c i = c j
      · apply Classical.byContradiction
        intro bad
        exact no ⟨i,all i,eq,decide_eq_true (by rwa [eq])⟩
      · have e : (!c i) = c j := by cases e : c i <;> cases t : c j <;> simp_all
        exact e ▸ accepts i (x i)
  exact evasive task c xs once (fun _ => false) (fun _ _ => trivial) (fun _ _ _ h => h)

theorem Split.recover (s : Split m f) : Wins m (returns f) 2 := by
  apply Can.ask s.first (by simp [s.price])
  intro o
  let z := s.choose o
  apply Can.ask (s.next (!z)) (by simp [s.price])
  intro t
  apply Can.done (fun a => z = a ∨ s.answer (!z) t = true)
  rintro x ⟨⟨_,hx⟩,ht⟩
  have tag : s.choose (m.read s.first x) = z := congrArg s.choose hx
  funext a
  apply propext
  by_cases eq : z = a
  · exact iff_of_true ((tag.trans eq) ▸ s.safe x) (.inl eq)
  · have other : a = !z := by cases a <;> cases e : z <;> simp_all
    rw [or_iff_right eq, s.check x a (tag ▸ eq)]
    rw [other,ht]

theorem Split.full_upper (s : Split m f) (xs : List I) (once : xs.Nodup)
    (all : ∀ i, i ∈ xs) :
    Wins (block (fun _ : I => m)) (decideAll f) ((xs.map (fun _ => 2)).sum) := by
  classical
  apply prepare (E := fun _ : I => m) (fun _ => s.recover) xs once (k := 0)
  intro z
  by_cases possible : ∃ a, ∀ i, z i a
  · obtain ⟨a,valid⟩ := possible
    apply Can.done (some a)
    exact fun _ hx i => (hx.2 i (all i)).symm ▸ valid i
  · apply Can.done none
    rintro x hx ⟨a,good⟩
    exact possible ⟨a,fun i => (hx.2 i (all i)) ▸ good i⟩

theorem Split.full (s : Split m f) (n k : Nat) (atLeastTwo : 2 ≤ n) :
    Wins (block (fun _ : Fin n => m)) (decideAll f) k ↔ 2*n ≤ k := by
  let c := fun i : Fin n => decide (i.val = 0)
  have onto : ∀ a, ∃ i, c i = a := by
    rintro (_|_)
    · exact ⟨⟨1,by omega⟩,rfl⟩
    · exact ⟨⟨0,by omega⟩,rfl⟩
  have count (xs : List (Fin n)) : (xs.map (fun _ => 2)).sum = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [ih]; omega
  have size := count (List.finRange n)
  rw [List.length_finRange] at size
  rw [← size]
  exact ⟨fun h => s.full_lower h c onto _ (List.nodup_finRange _) List.mem_finRange,
    fun fits => (s.full_upper _ (List.nodup_finRange _) List.mem_finRange).restrict
      (fun _ _ => trivial) fits⟩

end DecisionTree
