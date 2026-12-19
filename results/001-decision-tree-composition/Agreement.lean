import Promises

namespace DecisionTree

variable {X Y Q O I : Type} {E : Lab X Q O} {f : X → Y → Prop}
    {u v : Y} {w : X} {p d : Nat}

def diagonal (u v : Y) (y : I → Y) (a : Y) :=
  (a = u ∨ a = v) ∧ ∀ i, y i = a

def consensus (f : X → Y → Prop) (u v : Y) :=
  promised (attach (fun _ : I => f) (diagonal u v))

theorem diagonal_buy (i : I) (u v : Y) (p : Nat) :
    Wins (whole (fun _ : I => p)) (promised (diagonal u v)) p := by
  apply Can.ask i (Nat.le_refl _)
  intro o
  apply Can.done o
  rintro y ⟨_,answer⟩ ⟨a,valid,eq⟩
  have same : o = a := Eq.trans (Eq.symm answer) (eq i)
  exact same.symm ▸ ⟨valid,eq⟩

def Free (w : X) (xs : List I) (S : (I → X) → Prop) :=
  ∀ x, (∀ i, i ∉ xs → x i = w) → S x

theorem last_column (feasible : ∀ x, Dom f x)
    (diff : u ≠ v) (wu : f w u) (wv : f w v)
    {k : Nat} {S : (I → X) → Prop}
    (plan : Can (block (fun _ : I => E)) (consensus f u v) S k)
    {xs : List I} {i : I} (h : i ∈ xs) (free : Free w xs S) :
    Wins E (exclude f) k := by
  classical
  let other := fun a => if a = u then v else u
  have test := focus plan i (fun _ => w)
  refine (test.map other (exclude f) ?_).restrict ?_ (Nat.le_refl _)
  · intro x a ok
    apply Classical.byContradiction
    intro no
    have force (y : Y) (good : f x y) : y = other a :=
      Classical.byContradiction fun ne => no ⟨y,good,ne⟩
    obtain ⟨b,hb⟩ := feasible x
    have choose : other a = u ∨ other a = v := by unfold other; split <;> simp
    have dom : Dom (attach (fun _ : I => f) (diagonal u v))
        (put (fun _ => w) i x) := by
      refine ⟨other a,fun _ => other a,?_,choose,fun _ => rfl⟩
      intro j
      by_cases eq : j = i
      · subst j; simpa [← force b hb] using hb
      · rw [elsewhere _ _ eq]
        rcases choose with e | e
        · exact e.symm ▸ wu
        · exact e.symm ▸ wv
    obtain ⟨y,valid,_,eq⟩ := ok dom
    have same : y i = other a := force _ (by simpa using valid i)
    have bad := same.symm.trans (eq i)
    unfold other at bad
    split at bad <;> grind
  · intro x _
    exact free _ fun j no => elsewhere _ _ fun e => no (e.symm ▸ h)

theorem diagonal_delay (feasible : ∀ x, Dom f x) (diff : u ≠ v) (wu : f w u) (wv : f w v)
    (price : ∀ q, d ≤ E.price q) (pos : 0 < p)
    (hard : ∀ k, k < p → ¬ Wins E (exclude f) k)
    {k : Nat} {S : (I → X) → Prop}
    (plan : Can (block (fun _ : I => E)) (consensus f u v) S k)
    (xs : List I) (clean : xs.Nodup) (live : xs ≠ []) (free : Free w xs S) :
    p + d * (xs.length - 1) ≤ k := by
  classical
  induction plan generalizing xs with
  | done a ok =>
    obtain ⟨i,mem⟩ := List.exists_mem_of_ne_nil xs live
    exact (hard 0 pos (last_column feasible diff wu wv (.done a ok) mem free)).elim
  | @ask S k query pay rest ih =>
    obtain ⟨i,q⟩ := query
    by_cases small : xs.length = 1
    · obtain ⟨j,mem⟩ := List.exists_mem_of_ne_nil xs live
      have h := last_column (E := E) feasible diff wu wv (.ask (i,q) pay rest) mem free
      simpa [small] using Nat.le_of_not_gt (fun short => hard k short h)
    · have size : 2 ≤ xs.length := by
        have : 0 < xs.length := List.length_pos_iff.mpr live
        omega
      have left : xs.length - 1 ≤ (xs.erase i).length := by
        by_cases mem : i ∈ xs
        · simp [List.length_erase_of_mem mem]
        · simp [List.erase_of_not_mem mem]
      have step := ih (E.read q w) (xs.erase i) (clean.erase i)
        (List.length_pos_iff.mp (by omega))
        (fun x hx => ⟨free x (fun j no => hx j fun e => no (List.mem_of_mem_erase e)),
          congrArg (E.read q) (hx i clean.not_mem_erase)⟩)
      have count := Nat.mul_le_mul_left d (show xs.length - 1 ≤ ((xs.erase i).length - 1)+1 by omega)
      rw [Nat.mul_succ] at count
      change E.price q ≤ k at pay
      change _ ≤ k - E.price q at step
      have := price q
      omega

def ExactOnPromises (I : Type) (E : Lab X Q O) (f : X → Y → Prop) (p : Nat) :=
  ∀ A : Type, ∀ G : (I → Y) → A → Prop, ∀ k,
    Wins (block (fun _ : I => E)) (promised (attach (fun _ => f) G)) k ↔
    Wins (whole (fun _ => p)) (promised G) k

theorem forget {A : Type} {m : Lab X Q O} {g : X → A → Prop} {k : Nat}
    (total : ∀ x, Dom g x) (h : Wins m (promised g) k) :
    Wins m g k := h.weaker fun x _ _ ok => ok (total x)

theorem every_width [Nonempty X] [Nonempty Y]
    (things : Band E f p p) (unique : Functional f) :
    ExactOnPromises I E f p := by
  have both := (complete (E := fun _ : I => E) (F := fun _ => f)
    (fun _ => things.feasible) (fun _ => p) (fun _ => p)).mpr (fun _ => things)
  exact fun _ _ _ => ⟨promised_lower (fun _ => things.feasible) both.1,
    promised_upper (functional_saturated (fun _ => unique) _) both.2⟩

theorem two_columns [Nonempty X] [Nonempty Y]
    (feasible : ∀ x, Dom f x) (diff : u ≠ v) (paid : ∀ q, 1 ≤ E.price q) (pos : 0 < p) :
    ExactOnPromises Bool E f p ↔ Band E f p p ∧ Functional f := by
  classical
  refine ⟨?_,fun h => every_width h.1 h.2⟩
  intro exactCost
  have other (b : Y) : ∃ a, b ≠ a := by
    by_cases e : b = u
    · exact ⟨v,e.symm ▸ diff⟩
    · exact ⟨u,e⟩
  have hard (k : Nat) (short : k < p) (win : Wins E (exclude f) k) : False := by
    have w := omit_at (E := fun _ : Bool => E) (F := fun _ => f)
      (i := false) (fun _ => feasible) win
    have high := (exactCost _ (avoidAt false) k).mp (w.weaker fun _ _ _ h _ => h)
    have forced := forget (g := avoidAt (Y := Y) false) (fun y => other (y false)) high
    exact (Nat.not_le.mpr short) (avoid_cost (fun _ => u) forced (fun _ => trivial))
  have enough : Wins E f p := by
    have ask : Wins (whole (fun _ : Bool => p)) (promised (identityAt (Y := Y) false)) p :=
      .ask false (Nat.le_refl _) fun o => .done o fun _ h _ => h.2
    have got := (exactCost _ (identityAt false) p).mpr ask
    have all (x : Bool → X) : Dom (attach (fun _ => f) (identityAt false)) x := by
      obtain ⟨y,valid⟩ := Classical.axiomOfChoice fun i => feasible (x i)
      exact ⟨y false,y,valid,rfl⟩
    apply (focus (forget all got) false (fun _ => Classical.ofNonempty)).weaker
    rintro x _ a ⟨y,ok,same⟩
    unfold identityAt at same
    subst a
    simpa using ok false
  have seen (a : Y) : ∃ x, Forces f x a := by
    obtain ⟨x,_,force⟩ := options (show Delay E f p (fun _ => True) 0 from hard) pos a
    exact ⟨x,force⟩
  refine ⟨⟨feasible,seen,enough,hard⟩,?_⟩
  intro w a b wa wb
  apply Classical.byContradiction
  intro ne
  have plan := (exactCost _ _ _).mpr (diagonal_buy false a b p)
  have bound := diagonal_delay feasible ne wa wb paid pos hard
    plan [true,false] (by simp) (by simp) (fun _ _ => trivial)
  simp at bound
  omega

end DecisionTree
