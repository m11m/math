import Halves

namespace DecisionTree.Plan

inductive Goal where
  | propose | fixed | decide
  deriving DecidableEq, Repr

inductive Finding (I : Type) where
  | candidate (side : Bool)
  | conflict (left right : I)
  deriving DecidableEq, Repr

variable {I : Type}

structure Log (I : Type) where
  more : List I
  result : Finding I
  deriving DecidableEq, Repr

def through (p : I → Bool) : List I → List I
  | [] => []
  | i :: xs => i :: if p i then [] else through p xs

theorem through_bound (p : I → Bool) (xs : List I) :
    (through p xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih => cases h : p i <;> simp [through,h,ih]

theorem trace_of_hit (p q : I → Bool) (xs : List I)
    (agree : ∀ i ∈ through p xs, p i = q i) :
    through p xs = through q xs ∧ xs.find? p = xs.find? q := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    have h := agree i (by simp [through])
    cases e : p i with
    | true => simp [through,← h,e]
    | false =>
      have rest := ih (fun j hj => agree j (by simp [through,e,hj]))
      simp [through,← h,e,rest.1,rest.2]

variable (xs : List I) (x y : I → Bool)

def dissent (a : Bool) := xs.filter fun i => x i != a
def majority := decide ((xs.filter x).length > xs.length / 2)
def stuck (i : I) := x i == y i

def ask (a : Bool) := through (stuck x y) (dissent xs x a)
def witness (a : Bool) := (dissent xs x a).find? (stuck x y)
def fits (a : Bool) := ∀ i ∈ xs, x i = a ∨ y i = a

def adaptive (check : Bool) (a : Bool) : Log I :=
  match witness xs x y a with
  | none => ⟨ask xs x y a,.candidate a⟩
  | some i =>
    if check then
      let more := ask xs x y a ++ ask xs x y (!a)
      match witness xs x y (!a) with
      | none => ⟨more,.candidate (!a)⟩
      | some j => ⟨more,if a then .conflict i j else .conflict j i⟩
    else ⟨ask xs x y a,.candidate (!a)⟩

def run (goal : Goal) : Log I :=
  match goal with
  | .propose => adaptive xs x y false (majority xs x)
  | .decide => adaptive xs x y true (majority xs x)
  | .fixed =>
    match xs with
    | [] => ⟨[],.candidate false⟩
    | i :: rest => ⟨rest,.candidate ((rest.find? (stuck x y)).map x |>.getD (x i))⟩

theorem success (a : Bool) : witness xs x y a = none ↔ fits xs x y a := by
  simp only [witness,dissent,List.find?_eq_none,List.mem_filter,bne_iff_ne,stuck,
    beq_iff_eq,fits]
  constructor
  · intro ok i mem
    have h := ok i
    cases a <;> cases b : x i <;> cases c : y i <;> simp_all
  · intro ok i h
    have := ok i h.1
    grind

theorem failure (a : Bool) (i : I) (hit : witness xs x y a = some i) :
    i ∈ xs ∧ x i = !a ∧ y i = !a := by
  obtain ⟨mem,diff⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hit)
  have same : x i = y i := eq_of_beq (show x i == y i from List.find?_some (p := stuck x y) (a := i) hit)
  have eq : x i = !a := by cases a <;> cases h : x i <;> simp_all
  exact ⟨mem,eq,same.symm.trans eq⟩

def Sound (check : Bool) : Finding I → Prop
  | .candidate a => (check = true ∨ ∃ b, fits xs x y b) → fits xs x y a
  | .conflict i j => check = true ∧ i ∈ xs ∧ j ∈ xs ∧
      x i = false ∧ y i = false ∧ x j = true ∧ y j = true

theorem required (i : I) (mem : i ∈ xs) (a : Bool) (p : x i = a) (q : y i = a)
    (legal : ∃ b, fits xs x y b) : fits xs x y a := by
  obtain ⟨b,h⟩ := legal
  have eq : a = b := (h i mem).elim (fun e => p.symm.trans e) (fun e => q.symm.trans e)
  exact eq.symm ▸ h

theorem correct (goal : Goal) : Sound xs x y (goal == .decide) (run xs x y goal).result := by
  cases goal with
  | propose =>
    unfold run adaptive
    cases e : witness xs x y (majority xs x) with
    | none => exact fun _ => (success _ _ _ _).mp e
    | some i =>
      obtain ⟨mem,p,q⟩ := failure _ _ _ _ i e
      exact fun h => required _ _ _ _ mem _ p q (h.resolve_left (by decide))
  | fixed =>
    cases xs with
    | nil => exact fun _ _ h => (List.not_mem_nil h).elim
    | cons j rest =>
      simp only [run]
      cases e : rest.find? (stuck x y) with
      | none =>
        intro _ i mem
        rcases List.mem_cons.mp mem with rfl|inTail
        · exact .inl rfl
        have h := List.find?_eq_none.mp e i inTail
        cases ex : x i <;> cases ey : y i <;> cases ej : x j <;> simp_all [stuck]
      | some i =>
        have same : x i = y i := eq_of_beq (show x i == y i from List.find?_some (p := stuck x y) (a := i) e)
        have mem := List.mem_cons_of_mem j (List.mem_of_find?_eq_some e)
        exact fun h => required _ _ _ _ mem _ rfl same.symm (h.resolve_left (by decide))
  | decide =>
    unfold run adaptive
    cases e : witness xs x y (majority xs x) with
    | none => exact fun _ => (success _ _ _ _).mp e
    | some i =>
      obtain ⟨mem,p,q⟩ := failure _ _ _ _ i e
      simp only [↓reduceIte]
      cases f : witness xs x y (!majority xs x) with
      | none => exact fun _ => (success _ _ _ _).mp f
      | some j =>
        obtain ⟨other,r,t⟩ := failure _ _ _ _ j f
        cases h : majority xs x <;> simp_all [Sound]

theorem recorded (a : Bool) (z : I → Bool)
    (same : ∀ i ∈ ask xs x y a, y i = z i) :
    ask xs x y a = ask xs x z a ∧ witness xs x y a = witness xs x z a :=
  trace_of_hit _ _ _ (fun i mem => by unfold stuck; rw [same i mem])

theorem local_adaptive (check a : Bool) (z : I → Bool)
    (same : ∀ i ∈ (adaptive xs x y check a).more, y i = z i) :
    adaptive xs x y check a = adaptive xs x z check a := by
  have before : ∀ i ∈ ask xs x y a, y i = z i := by
    intro i hi
    apply same
    unfold adaptive
    split <;> simp [hi]
    split
    · split <;> simp [hi]
    · exact hi
  obtain ⟨paid,eq⟩ := recorded _ _ _ _ _ before
  by_cases second : check = true ∧ witness xs x y a ≠ none
  · have after : ∀ i ∈ ask xs x y (!a), y i = z i := by
      intro i hi
      apply same
      cases e : witness xs x y a with
      | none => exact (second.2 e).elim
      | some j =>
        simp only [adaptive,e,second.1,↓reduceIte]
        split <;> simp [hi]
    obtain ⟨more,eq'⟩ := recorded _ _ _ _ _ after
    simp only [adaptive,paid,eq,more,eq']
  · cases check with
    | false => simp only [adaptive,paid,eq,Bool.false_eq_true,↓reduceIte]
    | true =>
      have yes : witness xs x y a = none := by simp_all
      simp only [adaptive,← eq,yes,paid]

theorem local_run (goal : Goal) (z : I → Bool)
    (same : ∀ i ∈ (run xs x y goal).more, y i = z i) :
    run xs x y goal = run xs x z goal := by
  cases goal with
  | propose | decide => exact local_adaptive _ _ _ _ _ _ same
  | fixed =>
    cases xs with
    | nil => rfl
    | cons j rest =>
      have h : rest.find? (stuck x y) = rest.find? (stuck x z) := by
        have both : ∀ i ∈ rest, stuck x y i = stuck x z i :=
          fun i hi => by simp only [stuck,same i hi]
        clear same
        induction rest with
        | nil => rfl
        | cons i rest ih =>
          obtain ⟨e,h⟩ := List.forall_mem_cons.mp both
          simp only [List.find?_cons,e,ih h]
      simp [run,h]

theorem lengths (a : Bool) :
    (dissent xs x a).length + (dissent xs x (!a)).length = xs.length := by
  have h := (List.filter_append_perm x xs).length_eq
  rw [List.length_append] at h
  cases a
  · simpa [dissent] using h
  · rw [Nat.add_comm]; simpa [dissent] using h

theorem smaller : (dissent xs x (majority xs x)).length ≤ xs.length / 2 := by
  have h := (List.filter_append_perm x xs).length_eq
  rw [List.length_append] at h
  unfold majority
  by_cases e : (xs.filter x).length > xs.length/2
  · simp [e,dissent]; omega
  · simpa [e,dissent] using Nat.le_of_not_gt e

theorem price (goal : Goal) :
    (run xs x y goal).more.length ≤
      match goal with
      | .propose => xs.length / 2
      | .fixed => xs.length - 1
      | .decide => xs.length := by
  have bound (a : Bool) : (ask xs x y a).length ≤ (dissent xs x a).length :=
    through_bound _ _
  have one := Nat.le_trans (bound _) (smaller xs x)
  cases goal with
  | fixed => cases xs <;> simp [run]
  | propose => simp only [run,adaptive,Bool.false_eq_true,↓reduceIte]; split <;> exact one
  | decide =>
    have two := Nat.add_le_add (bound (majority xs x)) (bound (!majority xs x))
    rw [lengths] at two
    simp only [run,adaptive,↓reduceIte]
    split
    · exact Nat.le_trans one (Nat.div_le_self _ _)
    · split <;> simpa using two

theorem complement {X : Type} (f : X → Bool → Prop) (v w : X → Bool)
    (ok : ∀ i, f i (v i)) :
    (∀ i a, f i a ↔ v i = a ∨ w i = a) ↔
    ∀ i, (v i ≠ w i ↔ f i false ∧ f i true) := by
  constructor
  · intro h i
    rw [h,h]
    cases v i <;> cases w i <;> decide
  · intro h i a
    have both := h i
    have yes := ok i
    cases e : v i <;> cases t : w i <;> cases a <;> simp_all

end DecisionTree.Plan
