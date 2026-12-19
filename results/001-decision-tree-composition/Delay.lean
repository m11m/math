import Blocks

namespace DecisionTree

variable {X Y Q O I A : Type}

def exclude (F : X → Y → Prop) (x : X) (omitValue : Y) :=
  ∃ y, F x y ∧ y ≠ omitValue

def Forces (F : X → Y → Prop) (x : X) (y : Y) := ∀ u, F x u → u = y

def Exposed (F : X → Y → Prop) := ∀ y, ∃ x, Forces F x y

def Delay (E : Lab X Q O) (F : X → Y → Prop) (p : Nat) (S : X → Prop) (spent : Nat) :=
  ∀ n, n + spent < p → ¬ Can E (exclude F) S n

theorem options {E : Lab X Q O} {F : X → Y → Prop} {p spent : Nat} {S : X → Prop}
    (hard : Delay E F p S spent) (room : spent < p) (y : Y) :
    ∃ x, S x ∧ Forces F x y := by
  apply Classical.byContradiction
  intro no
  apply hard 0 (by omega)
  apply Can.done y
  intro x inside
  apply Classical.byContradiction
  intro cannot
  exact no ⟨x,inside,fun u ok => Classical.byContradiction fun different =>
    cannot ⟨u,ok,different⟩⟩

theorem resist {E : Lab X Q O} {F : X → Y → Prop} {p spent : Nat} {S : X → Prop}
    (hard : Delay E F p S spent) (q : Q) (room : spent + E.price q < p) :
    ∃ o, Delay E F p (fun x => S x ∧ E.read q x = o) (spent + E.price q) := by
  apply Classical.byContradiction
  intro no
  let limit := p - spent - 1
  apply hard limit (by unfold limit; omega)
  apply Can.ask q (by unfold limit; omega)
  intro o
  apply Classical.byContradiction
  intro none
  refine no ⟨o,?_⟩
  intro n bound can
  exact none (can.restrict (fun _ h => h) (by unfold limit; omega))

def Backed (money : I → Nat) (total : Nat) :=
  ∀ list : List I, list.Nodup → (list.map money).sum ≤ total

theorem balance {cash : I → Nat} {total : Nat} (funds : Backed cash total) (i : I) :
    cash i ≤ total := by simpa using funds [i] (by simp)

variable [DecidableEq I]

def put {V : Type} (f : I → V) (i : I) (v : V) := fun j => if j = i then v else f j

@[simp] theorem here {V : Type} (f : I → V) (i : I) (v : V) : put f i v i = v := by simp [put]

@[simp] theorem elsewhere {V : Type} (f : I → V) {i j : I} (v : V) (h : j ≠ i) :
    put f i v j = f j := by simp [put,h]

theorem settle {cash : I → Nat} {total : Nat} (funds : Backed cash total) (i : I) (v : Nat) :
    Backed (put cash i v) (total - cash i + v) := by
  have unchanged (xs : List I) (no : i ∉ xs) :
      xs.map (put cash i v) = xs.map cash := by
    exact List.map_congr_left fun j h => elsewhere _ _ (fun e => no (e ▸ h))
  intro xs clean
  by_cases present : i ∈ xs
  · have h := funds xs clean
    rw [((List.perm_cons_erase present).map cash).sum_nat, List.map_cons, List.sum_cons] at h
    rw [((List.perm_cons_erase present).map (put cash i v)).sum_nat,List.map_cons,List.sum_cons,
      here,unchanged _ clean.not_mem_erase]
    omega
  · have h := funds (i :: xs) (List.nodup_cons.mpr ⟨present,clean⟩)
    rw [List.map_cons,List.sum_cons] at h
    rw [unchanged _ present]
    omega

def Box {V : Type} (S : I → V → Prop) (x : I → V) := ∀ i, S i (x i)

def Matched (E : Lab X Q O) (F : X → Y → Prop) (price : Nat)
    (S : X → Prop) (T : Y → Prop) (credit : Nat) :=
  ((∀ y, T y) ∧ (∀ y, ∃ x, S x ∧ Forces F x y) ∧ Delay E F price S credit) ∨
  (∃ x, (∀ u, S u → u = x) ∧ S x ∧ ∀ y, T y → Forces F x y)

omit [DecidableEq I] in
theorem realize {E : I → Lab X Q O} {F : I → X → Y → Prop} {p money : I → Nat}
    {S : I → X → Prop} {T : I → Y → Prop}
    (state : ∀ i, Matched (E i) (F i) (p i) (S i) (T i) (money i))
    (y : I → Y) (valid : Box T y) :
    ∃ x, Box S x ∧ (∀ i, Forces (F i) (x i) (y i)) := by
  have each (i : I) : ∃ x, S i x ∧ Forces (F i) x (y i) := by
    rcases state i with ⟨_,all,_⟩ | ⟨x,_,here,same⟩
    · exact all _
    · exact ⟨x,here,same _ (valid i)⟩
  obtain ⟨f,h⟩ := Classical.axiomOfChoice each
  exact ⟨f,fun i => (h i).1,fun i => (h i).2⟩

theorem charge {E : I → Lab X Q O} {F : I → X → Y → Prop}
    {G : (I → Y) → A → Prop} {p : I → Nat} {support : (I → X) → Prop} {k : Nat}
    (h : Can (block E) (attach F G) support k)
    (S : I → X → Prop) (T : I → Y → Prop) (money : I → Nat) (total : Nat)
    (inside : ∀ x, Box S x → support x)
    (state : ∀ i, Matched (E i) (F i) (p i) (S i) (T i) (money i))
    (funds : Backed money total) :
    Can (whole p) G (Box T) (k + total) := by
  induction h generalizing S T money total with
  | done a ok =>
    apply Can.done a
    intro y valid
    obtain ⟨x,inS,force⟩ := realize state y valid
    obtain ⟨v,chosen,good⟩ := ok x (inside x inS)
    have eq : v = y := funext fun i => force i _ (chosen i)
    exact eq ▸ good
  | @ask U k q price rest ih =>
    obtain ⟨i,q⟩ := q
    change (E i).price q ≤ k at price
    rcases state i with ⟨openT,offer,hard⟩ | ⟨x,fixed,_⟩
    · have saved := balance funds i
      by_cases cheap : money i + (E i).price q < p i
      · obtain ⟨o,still⟩ := resist hard q cheap
        let part := fun x => S i x ∧ (E i).read q x = o
        have child := ih o (put S i part) T (put money i (money i + (E i).price q))
          (total - money i + (money i + (E i).price q))
        refine (child ?_ ?_ (settle funds _ _)).restrict (fun _ h => h) ?_
        · intro x ok
          have step : part (x i) := by simpa using ok i
          refine ⟨inside x ?_,step.2⟩
          intro j
          by_cases eq : j = i
          · subst j; exact step.1
          · simpa [eq] using ok j
        · intro j
          by_cases eq : j = i
          · subst j; rw [here,here]
            exact .inl ⟨openT,options still cheap,still⟩
          · simpa [eq] using state j
        · change k - (E i).price q + (total - money i + (money i + (E i).price q)) ≤ k + total
          omega
      · apply Can.ask i (by change p i ≤ _; omega)
        intro y
        obtain ⟨x,hx,force⟩ := offer y
        let sx := put S i (fun v => v = x)
        let ty := put T i (fun v => v = y)
        have child := ih ((E i).read q x) sx ty (put money i 0) (total - money i + 0)
        refine (child ?_ ?_ (settle funds _ _)).restrict ?_ ?_
        · intro w ok
          have same : w i = x := by simpa [sx] using ok i
          refine ⟨inside w ?_,congrArg ((E i).read q) same⟩
          intro j
          by_cases eq : j = i
          · subst j; exact same.symm ▸ hx
          · simpa [sx,eq] using ok j
        · intro j
          by_cases eq : j = i
          · subst j
            simp only [sx,ty,here]
            exact .inr ⟨x,fun _ eq => eq,rfl,fun v eq => eq.symm ▸ force⟩
          · simpa [sx,ty,eq] using state j
        · rintro v ⟨before,ans⟩ j
          by_cases eq : j = i
          · subst j; simpa [ty] using (show v i = y from ans)
          · simpa [ty,eq] using before j
        · change k - (E i).price q + (total - money i + 0) ≤ k + total - p i
          omega
    · have child := ih ((E i).read q x) S T money total
      exact (child (fun w hw => ⟨inside w hw,congrArg ((E i).read q) (fixed _ (hw i))⟩)
        state funds).restrict (fun _ h => h) (Nat.add_le_add_right (Nat.sub_le _ _) _)

end DecisionTree
