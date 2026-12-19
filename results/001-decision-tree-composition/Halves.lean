import Offers

namespace DecisionTree

variable {X Q O : Type} {m : Lab X Q O} {f : X → Bool → Prop}

structure Split (m : Lab X Q O) (f : X → Bool → Prop) where
  first : Q
  next : Bool → Q
  choose : O → Bool
  answer : Bool → O → Bool
  price : ∀ q, m.price q = 1
  safe : ∀ x, f x (choose (m.read first x))
  check : ∀ x a, choose (m.read first x) ≠ a → (f x a ↔ answer a (m.read (next a) x) = true)
  hide : ∀ a q, ∃ x y, (∀ b, f x b) ∧ ¬ f y a ∧ m.read q x = m.read q y

def fee (z a : Bool) := if z = a then 1 else 2

def Split.offer (s : Split m f) : Offer m f fee where
  tag x := s.choose (m.read s.first x)
  base := 1
  deposit z a := by unfold fee; split <;> decide
  start := .ask s.first (by simp [s.price]) fun o =>
    .done (s.choose o) fun _ h => congrArg s.choose h.2
  finish z a := by
    by_cases eq : z = a
    · exact .done none fun x hx => (hx.trans eq) ▸ s.safe x
    · apply Can.ask (s.next a) (by simp [fee,eq,s.price])
      intro o
      by_cases hit : s.answer a o
      · apply Can.done none
        rintro x ⟨tag,same⟩
        exact (s.check x a (tag ▸ eq)).mpr (same.symm ▸ hit)
      · apply Can.done (some (!a))
        rintro x ⟨tag,same⟩ b valid
        have ne : b ≠ a := by
          intro e
          have h := (s.check x a (tag ▸ eq)).mp (e ▸ valid)
          exact hit (same ▸ h)
        cases a <;> cases b <;> simp_all

def Threat (f : X → Bool → Prop) (S : X → Prop) (d : Bool → Nat) :=
  (∃ x, S x ∧ ∀ a, f x a) ∧
  (∀ a, 0 < d a → ∃ x, S x ∧ Dom f x ∧ ¬ f x a) ∧
  (((∀ x, S x) ∧ ∃ z, d = fee z) ∨ ∀ a, d a ≤ 1)

def Split.defence (s : Split m f) : Defence m f where
  state := Threat f
  neutral h := h.1
  threat h := h.2.1
  keep := by
    rintro S d ⟨⟨w,sw,free⟩,_,big | small⟩ q
    · obtain ⟨all,z,rfl⟩ := big
      obtain ⟨x,y,nx,vy,e⟩ := s.hide (!z) q
      let v := fun a => if z = a then 0 else 1
      refine ⟨m.read q x,v,⟨⟨x,⟨all x,rfl⟩,nx⟩,?_,.inr ?_⟩,?_⟩
      · intro a live
        have diff : a = !z := by cases a <;> cases z <;> simp_all [v]
        exact ⟨y,⟨all y,e.symm⟩,⟨_,s.safe y⟩,diff.symm ▸ vy⟩
      · intro a; unfold v; split <;> decide
      · intro a; unfold v fee; rw [s.price]; split <;> decide
    · refine ⟨m.read q w,fun _ => 0,
        ⟨⟨w,⟨sw,rfl⟩,free⟩,fun _ h => False.elim (Nat.lt_irrefl _ h),.inr fun _ => Nat.zero_le _⟩,?_⟩
      intro a; simpa [s.price] using small a

theorem Split.initial (s : Split m f) (z : Bool) :
    s.defence.state (fun _ => True) (fee z) := by
  obtain ⟨x,_,neutral,_⟩ := s.hide z s.first
  refine ⟨⟨x,trivial,neutral⟩,?_,.inl ⟨fun _ => trivial,z,rfl⟩⟩
  intro a _
  obtain ⟨_,y,_,bad,_⟩ := s.hide a s.first
  exact ⟨y,trivial,⟨_,s.safe y⟩,bad⟩

variable {I : Type}

theorem both_bills (xs : List I) (z : I → Bool) :
    totalCost (fun _ => fee) xs z false = xs.length + (xs.filter z).length ∧
    totalCost (fun _ => fee) xs z true + (xs.filter z).length = xs.length * 2 := by
  induction xs with
  | nil => simp [totalCost,sumAt]
  | cons i xs ih =>
    cases e : z i <;> simp [totalCost,sumAt,fee,e] at * <;> omega

theorem tilt (xs : List I) (m : Nat) (h : m ≤ xs.length) (once : xs.Nodup) :
    ∃ z : I → Bool, (xs.filter z).length = m := by
  classical
  let z := fun i => decide (i ∈ xs.take m)
  have split : (xs.take m ++ xs.drop m).Nodup := by simpa using once
  have left : (xs.take m).filter z = xs.take m :=
    List.filter_eq_self.mpr fun _ mem => decide_eq_true mem
  have right : (xs.drop m).filter z = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i tail yes
    exact (List.nodup_append.mp split).2.2 i (of_decide_eq_true yes) i tail rfl
  refine ⟨z,?_⟩
  conv => lhs; arg 1; arg 2; rw [← List.take_append_drop m xs]
  rw [List.filter_append,left,right,List.append_nil,List.length_take,Nat.min_eq_left h]

theorem halves (xs : List I) (once : xs.Nodup) (k : Nat) :
    (∀ z, ∃ a, totalCost (fun _ => fee) xs z a ≤ k) ↔ xs.length + xs.length / 2 ≤ k := by
  constructor
  · intro yes
    obtain ⟨z,eq⟩ := tilt xs (xs.length/2) (by omega) once
    have := both_bills xs z
    obtain ⟨a,ok⟩ := yes z
    cases a <;> omega
  · intro fits z
    have := both_bills xs z
    by_cases small : (xs.filter z).length ≤ xs.length/2
    · exact ⟨false,by omega⟩
    · exact ⟨true,by omega⟩

theorem Split.exact (s : Split m f) (n k : Nat) :
    Wins (block (fun _ : Fin n => m)) (promised (shared (fun _ => f))) k ↔
    n + n/2 ≤ k := by
  rw [price_game (fun _ => s.offer) (fun _ => s.defence) (fun _ => s.initial)
    (List.finRange n) (List.nodup_finRange n) List.mem_finRange,
    halves _ (List.nodup_finRange n),List.length_finRange]

end DecisionTree
