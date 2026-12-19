import Layers

namespace DecisionTree

variable {X Y Q O I A : Type} {E : I → Lab X Q O}
    {F : I → X → Y → Prop} {p : I → Nat}

def Dom (g : X → A → Prop) (x : X) := ∃ a, g x a
def promised (g : X → A → Prop) (x : X) (a : A) := Dom g x → g x a

theorem onDomain {m : Lab X Q O} {g : X → A → Prop} {k : Nat} :
    Wins m (promised g) k ↔ Can m g (Dom g) k := by
  constructor
  · intro w
    exact (w.restrict (fun _ _ => trivial) (Nat.le_refl _)).weaker fun _ d _ h => h d
  · intro w
    suffices ∀ {S n}, Can m g S n →
        ∀ (T : X → Prop), (∀ x, T x → Dom g x → S x) → Can m (promised g) T n from
      this w _ (fun _ _ d => d)
    intro S n h
    induction h with
    | done a ok => exact fun _ sub => .done a fun x ht d => ok x (sub x ht d)
    | ask q pay _ ih =>
      exact fun _ sub => .ask q pay fun o => ih o _ fun x ht d => ⟨sub x ht.1 d,ht.2⟩

def Admits (F : I → X → Y → Prop) (x : I → X) (y : I → Y) :=
  ∀ i, F i (x i) (y i)

def Saturated (F : I → X → Y → Prop) (D : (I → Y) → Prop) :=
  ∀ x y z, Admits F x y → Admits F x z → D y → D z

variable {G : (I → Y) → A → Prop} {k : Nat}

theorem relax (feasible : ∀ i x, Dom (F i) x) (x : I → X) (a : A)
    (ok : promised (attach F G) x a) :
    attach F (promised G) x a := by
  by_cases h : Dom (attach F G) x
  · obtain ⟨y,valid,good⟩ := ok h
    exact ⟨y,valid,fun _ => good⟩
  · obtain ⟨y,valid⟩ := Classical.axiomOfChoice fun i => feasible i (x i)
    exact ⟨y,valid,fun ⟨b,good⟩ => (h ⟨b,y,valid,good⟩).elim⟩

theorem respect (sat : Saturated F (Dom G)) (x : I → X) (a : A)
    (ok : attach F (promised G) x a) :
    promised (attach F G) x a := by
  obtain ⟨z,vz,answer⟩ := ok
  rintro ⟨b,y,vy,good⟩
  exact ⟨z,vz,answer (sat x y z vy vz ⟨b,good⟩)⟩

theorem saturation_iff (D : (I → Y) → Prop) :
    Saturated F D ↔ ∀ G : (I → Y) → Bool → Prop, Dom G = D →
      ∀ x a, attach F (promised G) x a → promised (attach F G) x a := by
  constructor
  · intro h G dom
    exact respect (dom.symm ▸ h)
  · intro h x y z vy vz d
    let G := fun w : I → Y => fun a : Bool => D w ∧ a = true
    have dom : Dom G = D := by funext w; simp [Dom,G]
    apply Classical.byContradiction
    intro no
    obtain ⟨_,_,_,bad⟩ := h G dom x false
      ⟨z,vz,fun e => (no (dom ▸ e)).elim⟩ ⟨true,y,vy,d,rfl⟩
    contradiction

theorem promised_lower (feasible : ∀ i x, Dom (F i) x) (low : Floor E F p)
    (h : Wins (block E) (promised (attach F G)) k) :
    Wins (whole p) (promised G) k :=
  low _ _ _ (h.weaker fun x _ a => relax feasible x a)

theorem promised_upper (sat : Saturated F (Dom G)) (high : Ceiling E F p)
    (h : Wins (whole p) (promised G) k) :
    Wins (block E) (promised (attach F G)) k :=
  (high _ _ _ h).weaker fun x _ a => respect sat x a

def Functional (f : X → Y → Prop) := ∀ x y z, f x y → f x z → y = z

theorem functional_saturated (functions : ∀ i, Functional (F i)) (D : (I → Y) → Prop) :
    Saturated F D := by
  intro x y z vy vz d
  have eq : y = z := funext fun i => functions i _ _ _ (vy i) (vz i)
  exact eq ▸ d

theorem bool_exclusion (E : Lab X Q O) (f : X → Bool → Prop) (k : Nat) :
    Wins E (exclude f) k ↔ Wins E f k := by
  constructor
  · intro h
    apply h.map Bool.not f
    rintro x b ⟨a,ok,ne⟩
    cases a <;> cases b <;> simp_all
  · intro h
    exact h.map Bool.not (exclude f) fun x b good => ⟨b,good,by cases b <;> decide⟩

theorem binary_band {E : Lab X Q O} {f : X → Bool → Prop} {k : Nat}
    (possible : ∀ x, Dom f x) (pos : 0 < k)
    (enough : Wins E f k) (optimal : ∀ n, n < k → ¬ Wins E f n) :
    Band E f k k := by
  have delay : Delay E f k (fun _ => True) 0 :=
    fun n lt plan => optimal n lt ((bool_exclusion _ _ _).mp plan)
  refine ⟨possible,?_,enough,delay⟩
  intro b
  obtain ⟨x,_,force⟩ := options delay pos b
  exact ⟨x,force⟩

end DecisionTree
