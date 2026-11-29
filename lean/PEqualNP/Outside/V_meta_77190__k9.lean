import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77190__k9

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def tblFn (n a : ℕ) (x : Fin n → Bool) : Bool := a.testBit (tableIndex x)
lemma vecN (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by funext i; fin_cases i <;> rfl
lemma eqN {f g : BFn 6} (h : ∀ a0 a1 a2 a3 a4 a5 : Bool, f ![a0, a1, a2, a3, a4, a5] = g ![a0, a1, a2, a3, a4, a5]) : f = g := by
  funext x; rw [vecN x]; exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

namespace Leaf5454
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool), P s (inv a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section LocalProof
variable {α : Type} {inv : α → α} {meet join : α → α → α} {y : α}

theorem Run.done : Run inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : Run inv meet join y s xs) :
    Run inv meet join y s zs := fun P d q u b => q p (h P d q u b)

theorem Run.one {s a r} (save : Bool)
    (h : Run inv meet join y s (inv a :: kept save a r)) :
    Run inv meet join y (s + 1) (a :: r) := fun P d q u b => u save (h P d q u b)

theorem Run.two {s a b r} (c ka kb : Bool)
    (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s + 1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {P : ∀ t ws, Run inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h : Run inv meet join y s (inv a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k ⟨h', ih⟩ => ⟨Run.one k h', one k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

end LocalProof
theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by
  cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by
  cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest save _ ih =>
    have e1 : (inv a :: kept save a rest).map e
        = inv' (e a) :: kept save (e a) (rest.map e) := by
      simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

theorem wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) :=
  List.foldl_append

theorem length_wiresFrom (gs : List Gate) : ∀ w : List Bool,
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wiresFrom]
  | cons g gs ih =>
    intro w
    rw [wiresFrom_cons, ih]
    simp
    omega

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    exact ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ t, by
      rw [wiresFrom_cons, ht, List.append_assoc]⟩

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht⟩ := wiresFrom_prefix gs w
  rw [ht]
  exact List.getD_append _ _ _ _ h

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem split_at (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hgp : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp [hlt.le]⟩
  calc gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
    _ = gs.take p ++ gs[p] :: gs.drop (p + 1) := by rw [List.drop_eq_getElem_cons hlt]
    _ = gs.take p ++ g :: gs.drop (p + 1) := by rw [hgp]

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def SCleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ j ≠ k ∧ g.inputs = [j, k])

theorem SCleanGate.lt {m : ℕ} {g : Gate} (h : SCleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, _, hin⟩ <;> rw [hin] <;> simp_all

def SCleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → SCleanGate (n + p) g

def statVal (w : List Bool) : Sum Bool ℕ → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Sum Bool ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Sum Bool ℕ, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Sum Bool ℕ, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def simpNot (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, if c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, if c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] =>
      if j = k then (none, Sum.inr j) else (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, if c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, if c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] =>
      if j = k then (none, Sum.inr j) else (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List (Sum Bool ℕ)) : Option Gate × Sum Bool ℕ :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List (Sum Bool ℕ))
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, SCleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [simpAnd] at hg
    · cases a <;> simp [simpAnd] at hg
    · cases a <;> cases b <;> simp only [simpAnd, Option.mem_def] at hg
      all_goals try contradiction
      rename_i j k
      by_cases hjk : j = k
      · simp [hjk] at hg
      · simp only [hjk, ite_false, Option.some.injEq] at hg
        subst hg
        exact Or.inr ⟨Or.inl rfl, j, k, hv (Sum.inr j) (by simp), hv (Sum.inr k) (by simp), hjk, rfl⟩
    · simp [simpAnd] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [simpOr] at hg
    · cases a <;> simp [simpOr] at hg
    · cases a <;> cases b <;> simp only [simpOr, Option.mem_def] at hg
      all_goals try contradiction
      rename_i j k
      by_cases hjk : j = k
      · simp [hjk] at hg
      · simp only [hjk, ite_false, Option.some.injEq] at hg
        subst hg
        exact Or.inr ⟨Or.inr rfl, j, k, hv (Sum.inr j) (by simp), hv (Sum.inr k) (by simp), hjk, rfl⟩
    · simp [simpOr] at hg
  · rcases ins with _ | ⟨a, l⟩
    · simp [simpNot] at hg
    · cases a <;> simp only [simpNot, Option.mem_def] at hg
      · contradiction
      · rename_i j
        cases hg
        exact Or.inl ⟨rfl, j, hv (Sum.inr j) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_sound (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List (Sum Bool ℕ)) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b
      · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
      · rename_i c j; cases c <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j c; cases c <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j k
        by_cases hjk : j = k
        · subst hjk
          simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
        · simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b
      · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
      · rename_i c j; cases c <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j c; cases c <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j k
        by_cases hjk : j = k
        · subst hjk
          simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
        · simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def simpStep (n : ℕ) (acc : List (Sum Bool ℕ) × List Gate) (g : Gate) :
    List (Sum Bool ℕ) × List Gate :=
  let r := simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
  (acc.1 ++ [r.2], acc.2 ++ r.1.toList)

def simpPass (n : ℕ) (gs : List Gate) (acc : List (Sum Bool ℕ) × List Gate) :
    List (Sum Bool ℕ) × List Gate :=
  gs.foldl (simpStep n) acc

theorem simpPass_len (n : ℕ) (gs : List Gate) : ∀ acc : List (Sum Bool ℕ) × List Gate,
    (simpPass n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [simpPass]
  | cons g gs ih =>
    intro acc
    have h1 := ih (simpStep n acc g)
    have h2 : (simpStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [simpStep, List.length_append]
      cases (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 <;> simp
    have h3 : simpPass n (g :: gs) acc = simpPass n gs (simpStep n acc g) := rfl
    rw [h3, List.length_cons]
    omega

def SimpInv (n : ℕ) (x : List Bool) (w : List Bool) (acc : List (Sum Bool ℕ) × List Gate) : Prop :=
  acc.1.length = w.length ∧
  SCleanL n acc.2 ∧
  ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 x) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem simpPass_inv (n : ℕ) (x : List Bool) (hx : x.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List (Sum Bool ℕ) × List Gate),
      (∀ g ∈ gs,
        (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      SimpInv n x w acc →
      SimpInv n x (wiresFrom gs w) (simpPass n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (simpStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hcl, hi⟩ := h
    set w' := wiresFrom acc.2 x with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hx]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hvins : ∀ s ∈ ins, statValid (n + acc.2.length) s := by
      intro s hs
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
      exact (hi a).1
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by rw [lw']; exact hvins)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) x = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht⟩ := wiresFrom_prefix r.1.toList w'
    have hcl' : SCleanL n (acc.2 ++ r.1.toList) := by
      intro p g' hpg'
      cases hr1 : r.1 with
      | none =>
        rw [hr1] at hpg'
        simp only [Option.toList_none, List.append_nil] at hpg'
        exact hcl p g' hpg'
      | some g0 =>
        rw [hr1] at hpg'
        simp only [Option.toList_some] at hpg'
        by_cases hp : p < acc.2.length
        · rw [List.getElem?_append_left hp] at hpg'
          exact hcl p g' hpg'
        · have hpe : p = acc.2.length := by
            have := (List.getElem?_eq_some_iff.1 hpg').1
            simp at this
            omega
          subst hpe
          rw [List.getElem?_append_right le_rfl] at hpg'
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hpg'
          subst hpg'
          exact simplify_clean g.op (n + acc.2.length) ins hvins g0 (by simp [← hr, hr1])
    refine ⟨by simp [simpStep, hl], hcl', ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) x) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_len _ _ _ _ rfl, hl, getD_snoc_len _ _ _ _ rfl]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem exists_sclean {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ gs o, gs.length ≤ s ∧ SCleanL n gs ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hok : ∀ g ∈ C.gates,
      (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    refine ⟨?_, hlen⟩
    rcases hop with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  set init : List (Sum Bool ℕ) := List.ofFn fun i : Fin n => Sum.inr i.val
  set acc := simpPass n C.gates (init, [])
  have hinit : ∀ x : Fin n → Bool, SimpInv n (List.ofFn x) (List.ofFn x) (init, []) := by
    intro x
    refine ⟨by simp [init], by intro p g hg; simp at hg, ?_⟩
    intro i
    by_cases hi : i < n
    · simp [init, hi, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by simp [init]; omega),
          List.getD_eq_default _ _ (by simp; omega)]
      exact ⟨trivial, rfl⟩
  have hinv : ∀ x : Fin n → Bool,
      SimpInv n (List.ofFn x) (wiresFrom C.gates (List.ofFn x)) acc := fun x =>
    simpPass_inv n (List.ofFn x) (by simp) C.gates (List.ofFn x) (init, []) hok (hinit x)
  have hlen : acc.2.length ≤ s := by
    have := simpPass_len n C.gates (init, [])
    simp only [List.length_nil, zero_add] at this
    exact le_trans this hsz
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have h1 := ((hinv y).2.2 C.output).2
    have h2 := ((hinv y').2.2 C.output).2
    rw [hst] at h1 h2
    have e1 : wiresFrom C.gates (List.ofFn y) = C.wires (List.ofFn y) := rfl
    have e2 : wiresFrom C.gates (List.ofFn y') = C.wires (List.ofFn y') := rfl
    rw [← hev y, ← hev y']
    show (C.wires (List.ofFn y)).getD C.output false = (C.wires (List.ofFn y')).getD C.output false
    rw [← e1, ← e2, ← h1, ← h2]
    rfl
  | inr o =>
    obtain ⟨y, _, _⟩ := hnc
    have ho : o < n + acc.2.length := by
      have hv := ((hinv y).2.2 C.output).1
      rw [hst] at hv
      exact hv
    refine ⟨acc.2, o, hlen, (hinv y).2.1, ho, ?_⟩
    intro x
    have hv := ((hinv x).2.2 C.output).2
    rw [hst] at hv
    have e1 : wiresFrom C.gates (List.ofFn x) = C.wires (List.ofFn x) := rfl
    rw [← hev x]
    show (wiresFrom acc.2 (List.ofFn x)).getD o false = (C.wires (List.ofFn x)).getD C.output false
    rw [← e1, ← hv]
    rfl

def redir (m a : ℕ) : ℕ := if m < a then a - 1 else a

theorem redir_lt {m b a : ℕ} (hm : m ≤ b) (ha : a < b + 1) (hne : a ≠ m) : redir m a < b := by
  unfold redir
  split <;> omega

theorem redir_inj {m a b : ℕ} (ha : a ≠ m) (hb : b ≠ m) (heq : redir m a = redir m b) :
    a = b := by
  unfold redir at heq
  split at heq <;> split at heq <;> omega

theorem getD_drop_wire (w₁ u : List Bool) (b : Bool) (a : ℕ) (hne : a ≠ w₁.length) :
    (w₁ ++ u).getD (redir w₁.length a) false = (w₁ ++ [b] ++ u).getD a false := by
  unfold redir
  by_cases hlt : w₁.length < a
  · simp only [hlt, ite_true]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    have hlen : (w₁ ++ [b]).length = w₁.length + 1 := by simp
    rw [List.getElem?_append_right (by omega), hlen]
    congr 2
    omega
  · simp only [hlt, ite_false]
    have ha : a < w₁.length := by omega
    rw [List.getD_append _ _ _ _ ha]
    rw [List.append_assoc, List.getD_append _ _ _ _ ha]

theorem wiresFrom_drop_dead (w₁ : List Bool) (b : Bool) (post : List Gate) :
    ∀ u : List Bool,
      (∀ g ∈ post, w₁.length ∉ g.inputs) →
      ∃ u',
        wiresFrom (post.map fun g => ⟨g.op, g.inputs.map (redir w₁.length)⟩) (w₁ ++ u) = w₁ ++ u' ∧
        wiresFrom post (w₁ ++ [b] ++ u) = w₁ ++ [b] ++ u' := by
  induction post with
  | nil => intro u _; exact ⟨u, rfl, rfl⟩
  | cons g gs ih =>
    intro u hdead
    have hg : w₁.length ∉ g.inputs := hdead g List.mem_cons_self
    have hmap : (g.inputs.map (redir w₁.length)).map (fun i => (w₁ ++ u).getD i false)
        = g.inputs.map (fun i => (w₁ ++ [b] ++ u).getD i false) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      exact getD_drop_wire w₁ u b a (fun e => hg (e ▸ ha))
    set c := g.op.eval (g.inputs.map fun i => (w₁ ++ [b] ++ u).getD i false)
    obtain ⟨u', h1, h2⟩ := ih (u ++ [c]) (fun g' hg' => hdead g' (List.mem_cons_of_mem _ hg'))
    refine ⟨u', ?_, ?_⟩
    · simp only [List.map_cons, wiresFrom_cons, hmap]
      rw [List.append_assoc]
      exact h1
    · rw [wiresFrom_cons, List.append_assoc, List.append_assoc]
      rw [← List.append_assoc w₁ [b] (u ++ [c])]
      exact h2

theorem erase_dead (n : ℕ) (gs : List Gate) (o p : ℕ) (hcl : SCleanL n gs)
    (ho : o < n + gs.length) (hp : p < gs.length) (hne : n + p ≠ o)
    (hdead : ∀ (q : ℕ) (g : Gate), gs[q]? = some g → n + p ∉ g.inputs) :
    ∃ gs' o', gs'.length + 1 = gs.length ∧ SCleanL n gs' ∧ o' < n + gs'.length ∧
      ∀ x, val gs' n o' x = val gs n o x := by
  let gs' := gs.take p ++ (gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (redir (n + p))⟩
  let o' := redir (n + p) o
  have hlen' : gs'.length + 1 = gs.length := by
    simp [gs']
    omega
  have ho' : o' < n + gs'.length := redir_lt (by omega) (by omega) (Ne.symm hne)
  have hcl' : SCleanL n gs' := by
    intro q g hqg
    by_cases hqp : q < p
    · have h1 : gs'[q]? = gs[q]? := by
        simp only [gs']
        rw [List.getElem?_append_left (by simp; omega)]
        exact List.getElem?_take_of_lt hqp
      rw [h1] at hqg
      exact hcl q g hqg
    · have hlt' : q < gs'.length := (List.getElem?_eq_some_iff.1 hqg).1
      have hq1 : q + 1 < gs.length := by omega
      have h1 : gs'[q]? = ((gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (redir (n + p))⟩)[q - p]? := by
        simp only [gs']
        rw [List.getElem?_append_right (by simp; omega)]
        simp [Nat.min_eq_left (Nat.le_of_lt hp)]
      rw [h1, List.getElem?_map, List.getElem?_drop] at hqg
      have hidx : p + 1 + (q - p) = q + 1 := by omega
      rw [hidx] at hqg
      obtain ⟨g0, hg0, rfl⟩ := Option.map_eq_some_iff.1 hqg
      have hcl0 := hcl (q + 1) g0 hg0
      have hd0 := hdead (q + 1) g0 hg0
      rcases hcl0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hjk, hin⟩
      · refine Or.inl ⟨hop, redir (n + p) j, ?_, by simp [hin]⟩
        exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
      · refine Or.inr ⟨hop, redir (n + p) j, redir (n + p) k, ?_, ?_, ?_, by simp [hin]⟩
        · exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
        · exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
        · intro heq
          exact hjk (redir_inj (fun e => hd0 (by rw [hin]; simp [e]))
            (fun e => hd0 (by rw [hin]; simp [e])) heq)
  refine ⟨gs', o', hlen', hcl', ho', ?_⟩
  intro x
  unfold val
  have hsplit : gs = gs.take p ++ gs[p] :: gs.drop (p + 1) := by
    calc gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
      _ = gs.take p ++ gs[p] :: gs.drop (p + 1) := by rw [List.drop_eq_getElem_cons hp]
  set w₁ := wiresFrom (gs.take p) (List.ofFn x)
  have lw₁ : w₁.length = n + p := by
    rw [length_wiresFrom]
    simp [Nat.min_eq_left (Nat.le_of_lt hp)]
  have hdead_post : ∀ g ∈ gs.drop (p + 1), w₁.length ∉ g.inputs := by
    intro g hg
    obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hg
    rw [List.getElem_drop] at hgk
    rw [lw₁]
    have hlt_k : p + 1 + k < gs.length := by simp at hk; omega
    exact hdead (p + 1 + k) g (by rw [List.getElem?_eq_getElem hlt_k, hgk])
  set b := gs[p].op.eval (gs[p].inputs.map fun i => w₁.getD i false)
  obtain ⟨u', hu1, hu2⟩ := wiresFrom_drop_dead w₁ b (gs.drop (p + 1)) [] hdead_post
  have heq1 : wiresFrom gs' (List.ofFn x) = w₁ ++ u' := by
    simp only [gs', wiresFrom_append]
    rw [← lw₁]
    simpa [w₁] using hu1
  have heq2 : wiresFrom gs (List.ofFn x) = w₁ ++ [b] ++ u' := by
    conv_lhs => rw [hsplit]
    rw [wiresFrom_append, wiresFrom_cons]
    simpa [w₁, b] using hu2
  rw [heq1, heq2]
  show (w₁ ++ u').getD (redir (n + p) o) false = (w₁ ++ [b] ++ u').getD o false
  rw [← lw₁]
  exact getD_drop_wire w₁ u' b o (by rw [lw₁]; exact Ne.symm hne)

def Live (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : SCleanL n gs)
    (hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live gs o (p + 1) a)) := by
  have hplt : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases hnd p hplt with h | ⟨q, g', hg', hin⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin⟩
        have := (hcl q g' hg').lt _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : SCleanL n gs) (ho : o < n + gs.length)
    (hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs) :
    ∀ d p, p + d = gs.length →
      Run (invF (n := n)) meetF joinF (val gs n o) d ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1
          omega
    exact Run.perm (hperm.map (val gs n)) Run.done
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    have IH := ih (p + 1) (by omega)
    have hstep := live_succ n gs o hcl hnd p g hg
    have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
      (mem_liveList _ _ _ _ _).2 ⟨(hcl p g hg).lt a ha, Or.inr ⟨p, le_rfl, g, hg, ha⟩⟩
    have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
      Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
    have hvg := val_gate n gs p g hg (hcl p g hg).lt
    have hnd0 := nodup_liveList gs n o p
    rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hjk, hinp⟩
    · have hjm := hin j (by simp [hinp])
      have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
        List.perm_cons_erase hjm
      have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
      have hp2 : (liveList gs n o (p + 1)).Perm
          ((n + p) :: kept (decide (Live gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
        refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
        · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
          rw [mem_kept]
          rintro (⟨_, h⟩ | h)
          · exact hnew j hjm h.symm
          · exact hnew _ (List.mem_of_mem_erase h) rfl
        · intro a
          rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff]
          simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · by_cases haj : a = j
              · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
              · exact Or.inr (Or.inr ⟨haj, h1⟩)
          · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hjm, fun _ => h1⟩
            · exact Or.inr ⟨h2, fun h => absurd h h1⟩
      have hval : val gs n (n + p) = invF (val gs n j) := by
        funext x
        rw [hvg x, hop, hinp]
        simp [GateOp.eval, invF]
      have IH' := Run.perm (hp2.map (val gs n)) IH
      rw [List.map_cons, kept_map, hval] at IH'
      exact Run.perm (hp1.map (val gs n)).symm (Run.one _ IH')
    · have hjm := hin j (by simp [hinp])
      have hkm := hin k (by simp [hinp])
      have hke : k ∈ (liveList gs n o p).erase j :=
        (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
      have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
      have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
      have hp1 : (liveList gs n o p).Perm
          (j :: k :: ((liveList gs n o p).erase j).erase k) :=
        (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
      have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
          a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
        intro a
        rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
      have hp2 : (liveList gs n o (p + 1)).Perm
          ((n + p) :: kept (decide (Live gs o (p + 1) j)) j
            (kept (decide (Live gs o (p + 1) k)) k
              (((liveList gs n o p).erase j).erase k))) := by
        refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
        · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
          · rw [mem_kept, mem_kept]
            rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
            · exact hnew j hjm h.symm
            · exact hnew k hkm h.symm
            · exact hnew _ ((hmr _).1 h).2.2 rfl
          · rw [hmr]; simp
          · rw [mem_kept, hmr]
            rintro (⟨_, h⟩ | h)
            · exact hjk h
            · exact h.2.1 rfl
        · intro a
          rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
          simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · by_cases haj : a = j
              · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
              · by_cases hak : a = k
                · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
          · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hjm, fun _ => h1⟩
            · exact Or.inr ⟨hkm, fun _ => h1⟩
            · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
      have IH' := Run.perm (hp2.map (val gs n)) IH
      have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
          then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
        funext x
        rw [hvg x, hinp]
        rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval, meetF, joinF]
      rw [List.map_cons, kept_map, kept_map, hval] at IH'
      exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')

open Classical in
theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  have hex : ∃ m, ∃ gs o, gs.length = m ∧ SCleanL n gs ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
    obtain ⟨gs, o, hl, hcl, ho, hev⟩ := exists_sclean f hnc s h
    exact ⟨gs.length, gs, o, rfl, hcl, ho, hev⟩
  set m := Nat.find hex
  have hm_le : m ≤ s := by
    obtain ⟨gs, o, hl, hcl, ho, hev⟩ := exists_sclean f hnc s h
    exact le_trans (Nat.find_min' hex ⟨gs, o, rfl, hcl, ho, hev⟩) hl
  obtain ⟨gs, o, hlen, hcl, ho, hev⟩ := Nat.find_spec hex
  have hnd : ∀ p, p < gs.length → n + p = o ∨
      ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs := by
    intro p hp
    by_contra! hbad
    obtain ⟨hne, hdead⟩ := hbad
    obtain ⟨gs', o', hlen', hcl', ho', hev'⟩ := erase_dead n gs o p hcl ho hp hne hdead
    have hlt : gs'.length < m := by omega
    exact Nat.find_min hex hlt ⟨gs', o', rfl, hcl', ho', fun x => (hev' x).trans (hev x)⟩
  refine ⟨gs.length, by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact run_live n gs o hcl ho hnd gs.length 0 (by omega)

abbrev fG : BFn 4 := fun x => decide (3 ≤ (List.ofFn x).count true)

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true, kept, List.mem_cons] at hmem
    · rcases hmem with rfl | hr
      · simp [ha, hm]
      · exact hw _ (by simp [hr])
    · rcases hmem with rfl | rfl | hr
      · simp [ha, hm]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k + i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k + i) <;> simp_all

def lo (k : Nat) := 2 ^ k - 1
def mask (k : Nat) := lo (k + k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k + i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k + k by omega, show k + i < k + k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k + i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k + i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := a ^^^ m
       f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
            (slack ≥ 2 && f (w :: a :: b :: r)))

theorem next_one {k a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((a ^^^ mask k) :: kept save a rest))
    (f : List Nat → Bool)
    (hf : ∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) :
    next (mask k) (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s + 2 - ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool)
    (hf : ∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) :
    next (mask k) (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool)
    (hf : ∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) :
    next (mask k) (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) →
      next (mask k) (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag)

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else false) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_run {k s ws} (h : NatRun (mask k) (goal k) s ws) (tag d : Nat)
    (hz : (tag &&& (tag <<< d)) = 0) (hm : moveBits tag d (mask k) = mask k)
    (hy : moveBits tag d (goal k) = goal k) :
    NatRun (mask k) (goal k) s (ws.map (moveBits tag d)) := by
  rw [← hy]
  exact Run.map _ (fun a => (move_hom tag d hz a (mask k)).2.2.trans (by rw [hm]))
    (fun a b => (move_hom tag d hz a b).1) (fun a b => (move_hom tag d hz a b).2.1) h

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k + i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih =>
    simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s + 1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k + i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k + i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s + 1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s + 1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s + 1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o + a) = true) :
    span f (a + b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (zs) (hz : NatRun (mask k) (goal k) s zs) : F zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h


def tgtFn : BFn 6 := fun x => (16764905287603191808 : ℕ).testBit (tableIndex x)

def rowsG : List ℕ := [18, 20, 22, 26, 28, 34, 17, 25, 28, 33, 37, 41, 17, 25, 26, 41, 42, 49, 22, 37, 38, 54, 3, 5, 7, 11, 13, 14, 3, 7, 11, 13, 14, 15, 15, 37, 19, 21, 23, 27, 29, 35, 19, 27, 30, 35, 39, 43, 21, 29, 30, 45, 46, 53, 30, 45, 46, 62, 19, 21, 23, 27, 29, 30, 35, 39, 43, 45, 46, 47, 31, 53]

def xsG : List ℕ := [0xef7cabeffef7cabec0, 0x77b754fed77b75402d, 0xfadbff516fadbc0516, 0x7ce3de9987ce01e998, 0xc0fe671df0002671df, 0xbf03b8e208003b8e20]

theorem rowsG_len : rowsG.length = 72 := by decide +kernel

theorem enc_inputsG :
    (List.ofFn fun (i : Fin 6) => (fun x : Fin 6 → Bool => x i)).map (fun a => encL a rowsG)
      = xsG := by decide +kernel

theorem enc_goalG : encL tgtFn rowsG = goal 36 := by decide +kernel

theorem maskG : mask 36 = 2 ^ rowsG.length - 1 := by rw [rowsG_len]; simp [mask, lo]

theorem proper_failG : ∀ zs ∈ xsG.sublists, zs ≠ xsG →
    (cov 36 zs &&& lo 36) ≠ lo 36 := by decide +kernel

theorem no_subG (noRunFull : ∀ s ≤ 8, ¬ NatRun (mask 36) (goal 36) s xsG) :
    ∀ s ≤ 8, ∀ zs : List ℕ, zs.Sublist xsG → NatRun (mask 36) (goal 36) s zs → False := by
  intro s hs zs hz h
  by_cases e : zs = xsG
  · subst e; exact noRunFull s hs h
  · exact proper_failG zs (List.mem_sublists.2 hz) e (required h)

theorem mainG (noRunFull : ∀ s ≤ 8, ¬ NatRun (mask 36) (goal 36) s xsG) :
    ¬ HasCircuitSize 6 tgtFn 8 := by
  intro h
  obtain ⟨s', hs', ws, hsub, hrun⟩ :=
    exists_run tgtFn ⟨pt 6 0, pt 6 19, by decide⟩ 8 h
  have hr : NatRun (mask 36) (encL tgtFn rowsG) s' (ws.map fun a => encL a rowsG) :=
    Run.map (fun a : BFn 6 => encL a rowsG)
      (fun a => by rw [maskG]; exact encL_inv a rowsG)
      (fun a b => encL_and a b rowsG) (fun a b => encL_or a b rowsG) hrun
  rw [enc_goalG] at hr
  refine no_subG noRunFull s' hs' _ ?_ hr
  rw [← enc_inputsG]
  exact hsub.map _

def NN : Nat → Nat
  | 2 => 8
  | 3 => 69
  | 4 => 300
  | 5 => 779
  | 6 => 598
  | 7 => 45
  | 8 => 1
  | _ => 0

def HT : Nat → Nat
  | 2 => 0xf5356699f35d646aed5290fc6a12d952493f7f062c5a91ce273e03962540130a
  | 3 => 0xffe2207afda7165df76989ecf3faf1baeb3ef42ee8e3e1dae7511610e32bd935e1429569d671a953d3fc2e35d056289ccf98389ecb89f589c99faf56c982a04ac29f4e91ba5c6a38b71740fdadfe0f0aad7aef6fa8e6534ca7dfca24a66070aba4111b92a2b06d52a26155d89a9a35f897cc28eb9276b8d98b8362548ac5725684ca19ed7d097a2378411758736fc61d7327c1f3700db8146dfc2ee468c4fabd68a829275d94ace35cb174735675d315540436b6521eedf851c2a2c34f8dc2884ebe24cf3b70821938e273ec336e511032d12e5d3161cbcb2f2ceb902dd43c372bbef9a82b5a30b227e7391826c26ef4252a66c822105ce91d040a8b17c58e6517c18fa11385e81c0f31706e0cefdc7b02539a61
  | 4 => 0xfc8acdc8fc1c0022fbf4f789fbd85ae8fbc383ccf8628656f72b8647f6f599b3f5d5245cf55474d8f5156801f4dfa1f1f4642af5f39c48aff364d856f3311784f22c5034f095dc82f0214156f0170da5ef9dd9a0ed867b24ed24321decf9f384ec3cb497ec222081ebed0cbdeb988fabeae2205fe976b6fae7d9def6e741d6bfe66d040fe6304b29e5af7ae5e55d08afe380337ee2c00148e2722db2e2655cd0e2406ea0df2ef89bdf22272fde3db50bdd74e373dd229956db9cf1d9db85edbedb793639daf74524d98134bad9510d83d620efcfd567f0aad39ad3bad38cae96d320abd3d30c941bd0ae2029cf54c6fccdb9e73fcdafdb30cd6b0188cd66becacd48faf2cd1156eacca142d1cbdf4d3fcb254433ca8eb280c5a40527c511dff9c43a347cc3285511c1a0e445beb33973bc4ac674bc09a509bb61c22eba1ce7d3b91e7444b7084801b6f0bd84b6ec0ea0b6e2ebd5b6bd4293b695c6d6b56cc0b7b4a66fc8b48eaeb1b3c8c960b32a87b6b2665d76b0f5a77bb0ecde4db0cb05a4b0bd4b74aff7f9b1afbd5d76ae18dbcdabea723ca9f2b095a942570aa9271c11a7316364a6d2b67ea59aa96ba4a3f0b2a3c51042a3620a1da29ff12b9f7f1dad9e42974b9cf19e129cc5728599ddc67698ff0bcc98aadaad9876744797c40a6696b32776963cd150962692a59407f11593cdb0d493175b3592936bf49223ec0890f4912490c3e528908d39da9051ce0f8ff927098e103a1c8d954b798ca1de9c8c800d9f8c0b19b38bdb59e18b3869d18a4b2d6489b501eb883e90a28838079e86eba5e28443f5cb842ecc7883c8bc1281027e2080edf76980b7477a8014487c7f6c7a837ecd9de57c947bc27ae335d07a76935378f0ca7f78ddf8f377eb57bd7736dec176d43e9576c9992f75f07716754a218b750403e474e58df374e0c1a4713334356fbeb5f66edbf2216d89d5bb6cee4e216c19629c6af05c7d694c6526694615856827dc8467e9f93c65fe993d659ef2c8625b8b4161d6b6256162d0ab60adb0065fd8c2905fc3da6a5f4a00845f09b8af5ef249fa5ec5f2d05cb4ff2a5b38e9005aac57655a2f97ab5877a6f957f20a05574c226556c0a90a537b52b6527252b3516a0b0850b4083f4f6211fb4ee741264eb8dc1b4de29d344dd234244cfb12cc4c3a701e4c24c5af4b9637ea4b7e908b4b590f974af7656c4ace69204ac00cfc49baa27647ad475746df6b384519196c42e5756c42257a6241a7ea864162384a3fc08bc23f5c06303ea976cc3e98f80a3e87977e3dc7f6973c2253b13ad8a71d3a3af7cc3a137c0f39b2683e395ce54b38730a6e38379ea336b918d63667811833b7214a330e5daa3259417130f4e6ce302461362f1404b32e38fda82d1e050c2bbef9a829fee1b029ab5cda297078cb28b9a2c8285a6ea627c0b3152738231d253179382458bd0d2207734721c5519021a59af41fe454e91ef7e4e01eab47b11d33680d1bfc52c01bba939e1b2715311af06dbd19698b0c18f02bbc17e765c717d663de17cf3860166da6c71385e81c1249bdf91211ec591174091e10818fe310537ce01020d2e40f8f6ae50dd130ad0ce342240ca3bffa0be5cffc0ba0f07a0a76cb7409bd7ec1090cfac908b9ea8407889e8606d81a8e05ed46b40426c3fc03a35305024691c9010a33f0
  | 5 => 0xff71aa9aff3cac04fee120abfeab07e1fea3fa8afe230c6afdabe17afda0d8dffd1decfcfcc8b5c0fc16ea15fbc13236fb842526fafecd73faaf0836fa5de647fa241820fa086354f8c01952f87345b0f8573c62f846b75df7e8fa05f7d54d78f7cee0b9f74c0078f6fa2113f6b45767f6788705f6767e4bf66a7f2cf4f9ff8df4a9225bf3c924d1f3c6710ff3b9dbb3f3718352f36511e2f3469253f31e09fff2ff9d48f2e48bb3f2c9b559f246a851f2020671f13d8e6ff11d7ab6f0170da5eee58c32eeaa335cee2fb399ee0370d7ed41e7d1ed095401ec9ab9d3ec71aaf0ec3b56d7eb5e9c33eb201999ea9d0de9ea97c942ea6675e4ea667326e99ca4f4e983c498e976b6fae9654254e917ee88e8d79f5fe8a75c61e89c3196e87c337de860b7dde80a5a09e7827475e76f6e36e741d6bfe6d36adae65f8744e5fdaef1e57429c3e4db738be48b5960e39b6003e38e3ec8e38c91c5e307eed7e2ff3b5ae2d24ed4e204f990e1f7f377e188e3e4e14aa559e0ca6131e0c5ba32e06a8230e061fec0e012a79bdfbbc216df870167df665b4bdf5aec10df183585df089622de94f2e8de37a70cdd9b01cadd8a505edd7ed3d0dd680cd8dd15ff4fdc274c5ddbd2933adbccb506dbc9e363dba04863db47b45ddb0253acda48ace9da14f196da0fce3bd926eb98d91309ded8afd984d820a1d5d7d1dffad710e661d6b2fc17d6a8d9dbd5e416b0d58feb0fd58f1912d5620d9bd523aed4d504e284d47a4bdad42ff71ad2bbda97d2add1d5d29f3a05d28a68a9d241c659d18736ecd13412d5d0fefae9d055886ed03599d6d013734fcff2f5e1cfa82460cfa5a014cf55da1bcf471c21cee946fbced49ea1ceae40a3ce6d2d0dce675442ce51fdd4ce41f4adcdafdb30cd946fe5cd117c81ccd35345cc1c12c4cb55390fcb4d3e98cb4757ebcaf4d658cadd70f4cabf1048ca81b550c9e2e2d2c9de11fec97fb278c950e85ac94446adc8f74bf3c8de8609c8cda4f8c87a3807c86d7c88c7c02efbc74242cac72c8f4bc6c9437ac6af96c3c6a577fbc698c4bdc5f2ed5fc5d4b046c5a7727bc560e26fc52d0c32c41a6fa3c365e97bc28295ebc2589c02c203e097c2018ed8c1b5b1f9c09ac47dc07c63d1c020320ec01f9852c016536bc014f9fec00fa547bfb955abbf022b39be30a144bdf82253bdb74fddbda26c2ebd847570bd214516bce1adefbaf46c73bab05bddba63032dba291a4bb97f7d1cb8e5b13cb8cdabf6b8a162acb8397983b81e8eacb7a38dfeb6ef81edb695c6d6b6028217b5b95f0cb58b1fffb56cc0b7b50d252bb4f54660b464bc71b4279650b3c8c960b3a332c9b38891d2b34cabe4b2665d76b144bed7b1415a90b1299979b0cb05a4aff7f9b1af945ae5af307bdaae18b125ade4c927ad65f06cacf9778face832a5acde4075ac11beb2ac0c4d4fabb53a56ab5f364bab1fe7a9aac4f813aac4dab2aaad2970aa3b3d52aa1e2375aa1142ffa9e4e9d9a9d76d14a95c2daea92ee5eca8be19ada8900eeba8855d04a785a237a7316364a6f461fba6b901efa6a9f2f7a6946314a68d9b5da667d97aa60886bda60333dfa56ae59ca4a3f0b2a4077e98a3870c9da36da146a3331cd1a304b421a2f25fc9a2b2b44da280b128a251b0eaa11d51f7a01553da9f6c0ce19f391ff79f21901a9e42974b9d79dd039c24b4479b4549219aec6a519add821399a0b66598d78a6797f2e7bc97e4c29897dba922976d4fce974584e5965d9fa995ee1df69569541795671db4953732b794acae3594a19c959492a7ca9470c31a942f4e7d93cc29e192b05d8591d3402091ad4ed0919241b0917bc276915b55d4914222fa904ae2e88fa9faf58f5d108c8f111e868ebed6d08e5b593e8e167f968ca1de9c8c9411d18c8b94a88c8816628bc589bc8bab717f8b8bb0e78b8b50c98a1680b38999ac14895604ff8809393887f8782f87f8749d87dbb58687aa4850873ffee98719c83286e8d5398668b9bc864fecb38622170585b6c1d485912b54857fd5f884d2f266842ecc7883f0c8d3836fba6a82ea583b82ac18bd824c62538209144f812505ff811f2f0a80d3f67a80a2fcea803795a07fc76d1f7fb148c77f22ab017f034e3e7e426ae47e15609d7deec1247d3c82267d05964a7c50d2db7c4cdf407c3332897c2f49f77c25e1cd7bae226f7b3347637ae68f637a835f097a680c517a3813337a158df079baa57e7982e3fc78e566a078bbfc80785d764a784e7ece783d8df5778e69e376bc9097769cd9f876553edf7635c5a775ffff9775e89cfc758bb5477543af2e74c0a1c7748ca69b744028c773ba7790738f5dd0738d3f9773660d5c72ba8ab672a4e0dc72930169728b61de7275489d7267cabf7230dee3718078bb717683b27147187b7115b77a70a377bf6feb21846fea91fc6fcbc3946ea6d8ca6ea381456ddd06806dbd15496d427e276ca999e86c9295cd6c71f88f6b8977666b76dce96b37869c6adab1536a5db59269d29a1f69bc5adb693d8cf568f0823868e457566862346568067d5167bb7a00676a2178673ef86a6704b3c16691a32b65ca61e764fe7e4964c2c74c644ace2f639b8e6b6385ba76636864ed62d10f2f61bac83860dd9f0360c84cdd60a3836f60630b90602a9bbb601646fd5fbb9e2f5ea437ce5e4c54f85e3f5b3a5d489ace5d2b1a705ccf43155c51f5bb5be4eb4c5b5918925af38e1a5a716b295a42378d5a2c0ac259f0bd90598b1a5e593def525925b876591023d058a6dfbb58a1ec675882b85057f6325157e75b57572c15b956d210b3561f4cc755cb29f455866b67557c2ca155452f405513445654b52c0954ad0c3c53d0fe3a522f2a0051eae2464f0d3d7b4e08fc344e0003d84dc1a0774d5dfdcf4d3ef80b4d306c2d4d164d184beeb1eb4bdfe0b84babb4f94b8eeb914b3797bb4b298fe24b0a5ef34ae775fe4a6d1eec4a31e7494a3049fb49dc3dda49c1160049bc9d2c49b9104348ffa82348d55ae648bfb07748b1688048aaa6c648197b5347a705a847917d9346ff5e3c46c462cd461e7162455a922245231da543def504439de747437a5600434321f24325b1e7428674344251b1b7422fe612420d164f41dcbd9d41c864b741a7ea864191eb074130bba641206e0d40d31f7740a9bc7c4091291b408ecc873fe09f323fd397193f5c06303f25869a3f2583dc3e42d54e3e050fa83d4cee483cf3ff2a3c0598253b2211613b0371be3a9b8f7139e5dbad39d8901039c3aec7399c488d3987decc3964263f39237eeb38111b2a37f0642537cf373037be4c103783d90736e0d9a236b918d6367534b33647f49a36057d1c35f7d01335a47fcf35349df7347db8b33354039e331dbce4331ca4d533026be032b900ed3246fbf43216052131deb24331b9249131531e0a30f7b12330c0c54730b6e32930b18caf2fcd41d72f87702f2f7eeece2f07bd9f2eae59a22e90ed092de112102dd21a942d7a22ae2d7573ee2d41c7b92cc4e0aa2caa566e2c6f221f2ae173d82ad3e8702a93462729f7e33429e2bf8a29ab5cda293a40a528b72cc9289c6d1a27c55c9d27a0868927777d5f2766d11c2749795f26fa1f7826e326af268d7df1264647a22627138525c44e5825ad1647256ebd4a256ba64e25548d902541805225149924249985d2246f54fb23f32f8123ce969223c8eea0239e6599238f6e1d232c3dc322d9479c223cc2bb21d08d37218e7493210d132c20bb2262201e13e8200c4f4e1fe454e91fcd95ea1f40c6061f3ff6a11eac5b591ea1f3881e92904e1e67f31c1e2427861e1a83cc1de5d02b1d7d47a41cedbd3e1cb13bda1c1297521beb848a1be4670e1be0cf4f1bb8c68a1b57d5731b18bd0c1ada69871ab1fe151a8fd78e1a821a0f1a24889f19bc046419987d861970b7ae184a71e51810d424180fffa017e765c717d3851c178b5885174fb7841741a6a116ec871616ca66b516987703162cce8815aa71ac159ea4e11559d533153b748715284ebb14fd4a2a14d564211478666114714ea6146a23281466db5f143a93f11427d3941426d0c414046fc813a44cba13476ca012fc694f12e39ff412438626109839be103f6d981020d2e40fdd46ae0f267d220ee82b010ea9046b0e2fdf660d3eb9460cee67a80c0815880bc83c8c0b6b8b0a0b2b43490ab2d0230a42ddf40a38c7cf0993d173098d4447097e8f78095eee48091ec14708fd8b3108f6e28e08e62352087defe80833b41c07c742e1078ae9460763070006f754b50656f578065140570634f930055a7c56054df19804cfe3da03c8f31a03839f9e032dd56d032aa7b801b8884501b8235601327de600eda81d00ad2ba800861e8f
  | 6 => 0xffa85f25fefff0adfee120abfea3fa8afe4f0734fe39e4b0fd48bc13fd279f6dfcce0be2fcb33fd5fc91061bfc80c462fc31864cfbffda1efbadfbc1fb4b14a0fb09360ffa7f65a3fa6354c7fa3293b8f981ed19f96edc6ff8b8c8bef7bf48fcf72ab08bf7208c2bf6b5b46ef6ad68c3f6a34e1cf3605eb8f3093560f30569f4f28b5f6bf233267af2020671f1cff148f1caf2dcf1b14625f194ea55f078bfe0f048e623efd775ebef7f767bef6d4095ef01c78cee8c9019ee0370d7edb8657eed7c9c85ece80414ec7307f7ec1d14bfeb7e1333eb79dbd7eaca9e61eabbc06aea9e5b9fe90c95b8e8c688e9e870daa6e85f560be82e7e5de7ccddade76df481e717b266e6841cd7e5fd6cf2e5d8b2f2e5c74576e560c7b0e54503dbe4e7b7c3e4a5c1b5e49ead8ae49a2e81e3a44e47e39da3d7e33b28e5e3273d33e316cf5ae2f67d95e253054ee216467ee1b08f9ee1085413e0f3e51ee07913f3e06a8230e0219837dfcc8f1cdfa0929ddf721c63de5d5e3ade37a70cdddeb1b3dbbac07bdbb3204ddaa50b4cd9dcae54d9ccc67cd9775659d91fab77d8c23725d8bb7da9d8afd984d7afd935d73ff614d6ea63f1d6e397b1d5620d9bd4bb8c9dd4afedd1d438960fd3f92867d3ddfb4ad318d905d2c922d2d2add1d5d25e087cd202fb85d18332b4d123385bd0b9d4e9d0a45037cf34a9e2cf092dface6d2d0dce599652cdfc7081cdaa0c02cd99e5b1ccc71b23cb9972cfcb77faf6cb3c45c5cb2d74c9cb0817d5ca7fe598ca492d80ca3b8682ca30809cc9da1a96c97fb278c96e3e0dc8c11415c87d741ac80785fec7a61d0bc7089b0dc6c9437ac6af96c3c65fb0edc5f96fa1c571917fc54397bcc5404f6bc4c862c1c3dbc8eac3c77a13c3675f8bc34e9eefc34062c3c26fae5ec07c63d1bf976e1fbf2b9196be86cab8be575f88bdee96aabd59437fbd214516bd1c2ea9bcc5ee96bcc26823bcb2d931bcafe4c6bc7f734abc7d71d8bc1d0476bacfa770baa30addb9991c73b8fd0378b8397983b81cbc2eb75fd575b6fdc985b5600c23b51573f6b4232bb4b3c9880db2d98232b2952a39b208484db18375e4b0ceb066b069a061b0237c9aaef27835ade4c927adda0fb7ad65f06cad2a3923ad18806aacca016fac2f45adab772273aa7b7beaaa63891daa3b3d52aa10c062a9831d6da8900eeba8295a13a740c96da6f2daf8a6a9f2f7a68c03efa67fd4a1a6568c8da634f6c5a615bec7a5cc81e9a4afcbbea446bd3da4077e98a37dcce2a2a37185a1713840a0d2aec4a0674024a03a9663a021f7659e4747149c7833149c56387b9bd40abf9b89d5729b5940059b4ae13c9aecd0e69add82139a6b46fa995b5792994c49299894a35b981db09997fd155397e033e997a65c2d963b691d95df4aee9548d98d94c2c5709459ca6093e606b89363e3c793594fe39332e26e91df90e3917bc27690e117e48ff29a2f8f1228f28ed339a38e5b593e8cc790d28cc391da8c2805cd8b88ef028b6a8e568b0fa26f8af873ff8a89736c899e4d8988e91556884cbe9887e1a44287dbb58687c43c15863a976d85b6c1d4857fd5f884d2595684935f6583f0c8d383dd321882af5ea58280e56380fb96bc7fb6db6b7f501c317e9215fe7e61f34a7e0a12217d29b8d17c25e1cd7bc84f977b76bdd27b3347637aff8eed7ab04b657a835f0979d07b24799a85a1787a9b5a785d764a785c7a3d784e7ece77ce322b772675a876b8ea45767d3514764907247563a6eb74ad0b0c748ca69b740a667e73723270734e4fc1734c0f5b73449b0a7319f95d72e70c5a721dcec671b1e618717683b2715b8c8f714ebe6c70db138f70b29e5970abc55e70a377bf7002ba517000f8246ff1da436feb21846f55757e6ea5efe96e96f86d6e116e7a6d6e533e6cd6450a6c66ae5c6ba3f2386b8977666b2b16a36a26164169c7ba0769bc5adb6944faaf693b8cf9692f85f968e457566862346567f3c88067d2716467c3130267bb7a0067a660a2678be41367759c1b66a24980658539d164fe7e4964a3042e643220a0640892b06364ec856343b8f863079ea863047ddb6218605361d1f105610a4b0960db47c95ff5ef0a5fcd0e285e4c54f85e4a3fa85e03f39f5dd9bec55d7889cb5bcc63d35b46f7e85add963a5a90ceb15a14b7515991b00358fa653458c8ed3d58bdafa95838625356f077ce56d465ea56999c0455d0408255c0a33e55452f40550db2a154b52c095258ccde52171769515016d150ce7d0250c5fdba505579034ffaa2d44ff1f4444f76960a4edef3584e911d7f4e2ded254c117e154b298fe24a76bd3e49dfa2c149b9104349ae0abb48dceba94851c98c478260c6474a702146d812b7468bd08b467728a245b9caab459cb0aa44fbc9e2446856e74456d5694441f070443493c8442c685b43da20f5425166e6423bad3b41c864b741be086d41a714ca419a266541486872413218ad4130bba64072eb2d400810793f25869a3ec0e9853eb273ea3e9a3f323e42d54e3d85999f3d44a7443d1e66c13c7b89fa3b84a99b3adef6103a1428f239b43df239a30b053964d26b38e90c033899767737be4c103727ae53370d41db36ab7da53637335535bc5494356e0039353824a934ac05f2348b4eed33e5bed333e58f10337bc46a3354039e33265dcf33065d5f30f3f9a830d256b930999cbb30832ab33079d131302772be3013f911301348a52fdd2bef2f7a09b32f641c022f07bd9f2eb0efe92ea49f342d51cdf12c225af72b84b8522b2a081b2a5681b829e2d01229e2bf8a29a2e299295f43d029454136290c1e22290a0ce728f0ed2328bc7ee5289d9523264647a226407e3c25c44e5825124f6924f30de62412682723f3ba9823950a40238f6e1d232c3dc3230f217a22ff530e22b45c2f2248010f2174ce9b20e75cb0209427f9202b3929200c4f4e1fe013b31ebf28bf1ebbc87c1eac5b591e5ae8ac1d560d2a1d46aec81d03b5d81cae7b621c5e049c1c0c67051b0e52731b08897b1ad788d01ab1fe151a33ad0519f19def19d7e7bc1974b76219525dc91905203e18fa187918c870c218ad821a1826704117e036f8174fb7841741a6a1172ebf1416b3bbb91698770316420092162aa7f515798ad01559d533153b7487147c7c4814567ed513ec408313eaa24c1365517d12a4e4191283ea3d1214e61e1184ff4c10dc152c0fdd46ae0ee82b010eb47a420e582d290e488df70d13168a0cf286020c5801b00b36de59093956730915495a07d5a7be079892e807407b0706d3b29706817ad0062ebc3b05dded7b049bdf590425d40e0309ac9c0299206d01e25a2e01d41cd10001afba
  | 7 => 0xfbffda1efb4b14a0f96edc6ff048e623ea9e5b9fd8afd984d73ff614d2c922d2ce6d2d0dce599652cb77faf6c7a61d0bbe86cab8bdee96aa9b4ae13c93594fe38ed339a37e61f34a7aff8eed77ce322b7319f95d6e116e7a693b8cf95ff5ef0a515016d1474a7021423bad3b41a714ca413218ad3d85999f3964d26b353824a93079d1312f641c0223f3ba98232c3dc31826704114567ed513eaa24c1283ea3d1184ff4c10dc152c0e582d29079892e80299206d
  | 8 => 0x232c3dc3
  | _ => 0

def LT : Nat → Nat
  | 2 => 0x33333333
  | 3 => 0x444444444444444444444444444444444444444444444444444444444444444444444
  | 4 => 0x555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555455555555555555555555555
  | 5 => 0x66666666666666666666666666666666666666666666666566666666666666666566666666665666666666666666666666666666666666666666666666666666666666666666666666666666666666665666666666666666666666666666666666666666666666666666666666666666666665666566665666566655666666666666666666666666666566666666656666666666666656666666666666666666666666666666666666566666666666666666666666665666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666665666666666566666666666666666666666566666666666666666666666666666666666666665666666666666666666666666666666666666566666666666666666666666666666665666666666666666666666666666666566666666666666666666666666666666666666666666
  | 6 => 0x7766767777767777777777777777777777677777677677677777777777777777777777766777777777767776776776677677777766777677776776777777776777777677777777677766766777777777777677777767777777767776776777777777777676777777767767776777776776777776777776777677767777777677777767777677777777777767766776777677777667767767776767767777677777767767777767766777777776777677766777677777677777777777776777777777677777777767677777777777776776777777777677777777767777767767776777777777677677777777777767777777677776677777777677777767676777776677777777677667777777777677777777777667767776677777766776677777777777776777777777
  | 7 => 0x777676776766777777777777777777677676777677777
  | 8 => 0x6
  | _ => 0

def DT : Nat → Nat
  | 2 => 0x843a170000000001a8b849000000000353233c000000000566686e000000000ced6ca20000000015b9a1880000000035364920000000005667862
  | 3 => 0xb84911a620000001c1ae4f0dc0000002cd509a26c000000732a73c3c0000000e648cf06e0000001347e9d8dc00000037d6b9e1b800000058e789b310000000d4dc248780000001ccae4f0ce00000033b88b814400000061ae134370000000ad4d11a6e000000166a74f136000000268fd3c1880000005ba24e85c0000000b3489366e0000001c3adcf0dc000000311709a1880000006a6e1234d8000000e656e686e0000001a9b8489360000003b10f742e4000000732b33c3700000009e3f4ec62000000164923a07c0000002b6fa7414400000059a489b310000000843a0f04b00000019dadd20dc00000030d709e18800000056a788d310000000e0dc2566e00000017091234c40000002b5344d9b80000005c29d344d8000000dddc2486e0000001bbb84f0dc0000002e0fa5a9b800000048dd0781f0000000e656e78620000001ccb84acce0000002e1509a2340000006f2e13c338000000c459a686e0000001beb84f0ce0000002b934469b8000000572689b310000000e655e786e0000001a9aa4f0f00000003b312742e000000056a789b310000000b843dd0b800000017099234dc0000002e1324d9880000006a6e124420000000d4dc2489b00000016e893a16e0000002e122469b800000075e24e85c8000000e6592486e0000001ccb24f0dc00000037fa9b849000000058e649b370000000b348936620000001ccadcf0dc000000311669e188000000572788d310000000e23e9366e
  | 4 => 0x24f12742e0dc00006a6e1549e26c0000e65c2449b3100001ccb8555364b0000268fd6ba6cdc00005c27912479880000e65c2a13c3c00001beb84f17a5a00002e1529e234dc000057a78fd741b80000b84d6249b3100001669e448f06200002d7127419ca6000049e24e54d9a80000e6622e13c3100001a9b855a489b000035370ab4f108000054e7912741e00000df58e789b3700001a9b855a789b00003b19d8926cdc0000626e13c469880000b5cf2246e1980001e2ec449d0b900003995c9e1e0dc000059a78fa4d9880000b83e9d09b28000015ba43e9d06e000030f709e3a0ce00005c26912469b8000091c49d0783700001709a449366200003a9ccb84acdc00004e224e8499b80000b354a789b3100001cca4cf0f06e0000383707d26cdc0000732e14f9e26c0000b84f224b53700001669e3f53662000024f127426ccc0000732e1243c1b80000b8411d09b2580001c1c4dc2786e0000399707d2e4dc00005ba1ee84d92c0000e65c2a1344d80001669a4491a6e00003b312741e09600007537d709e1b80000ce5c2249b3700001669a449366200003995b9e26cdc00005c21ee83c12c0000d4dc249124d8000170923a1366200002790a741e0dc000057279127419c0000e6572689b3700001c1b8448dc530000385707d26cdc00004f212e83c1b8000093c49d0783500001c7b83e9366e0000337708926cdc0000626cd344d9b80000c3dc2788d3100001ccb857a786e00003997087a6c9600004e224e8489b80000b34f1829b3100001c6b83e9366e00002e1569e234c400007324f124d9a800009e421d0783700001689e44936620000399707d26cce00005c269123b1b80000e656e7912370000187b84d1366e0000399708da6cdc000073313709e19c00009e3f5ae9b3100001d1b8449d0bb00002a93c741e07c00006f2e13c4d9b80000b7449d09b2580001707d3a13651000039970a9cf1360000732b53c4d9b800009c449d09b2c00001707d3511a6e000037d709e26cdc00005c1f4d44d9880000cedc1f49b2880001cc9e3f4f06e00002790774244dc00004e224e83c1b80000e65c29d3c4d80001669a448ec6e00003997091a6cdc000073309709e1b80000dedc2789b3700001a99e3f4f06e00002e1247426c7c0000732e1224d9b80000d4dc2ad3c3c00001709e4491a6200002cd569a26cdc00005c21ee85c92c000093c35d09b3500001347eba0f06e000039988b84f0dc000059a6d124d9b80000b84d2247831000019db8499366e000039970a84f11a00006d70f709e1b80000dfdc248e81f0000127893a0f06600002cd3c89234c400005c268fa469b800009e41dd0783700001709a3e9366200002d5127426c9600005c20adf3714c0000b854a78863700001ccae4f0dc5a00003af127426c96000059e69124d9b80000b354a789b3700001ccc459a786e0000399659e26cdc0000732b93c469b80000b854a689b3100001abb854a789b00002e1347ea34dc00005ae24e8371540000e6572789b31000016e893a0ee4b00002e1347ea6cc40000732e15b9e1b80000c4d9a789b3100001ccb8542849b00002e1529e2c13600005c218e84d92c0000b34d2249b3700001709a449366300003997092234dc0000676e1125c9b80000d5dc2a53c430000187b5cf1d06e000036d9fc3dc0dc0000732e1244d9880000ae4f20ae83700001707dba1365100003953c849e0dc000073279093c1b80000b843dd09a2580001e2b8449d0b800002e13c891d8c400006a6e1529e26c0000e24f2249b3700001ccb83e9366a000030f709e26cc400004f212e24d9600000e6572786e2100001aab854a789b000027909711e0dc00005c268c1469b80000e661678783700001709a30536620000353709e4993600005ba24e83c12c0000b83e9d078288000138893a0f05800002cd3c891d8c40000732b73c7d1b80000df5c27878370000138893a12c5800002e0fa7426c9e000049e1ae54d9b80000e65ba249b258000186b84f1d06e0000399707d26ca200005c27912338c40000cedc2249b3380001d4e6572786e0000399388926cb0000059aad3c4d9880000dedc27878370000170923a0f03e000039938891e0dc00004f1fae83c1880000b84ae24e8338000170843a1364b00002e13c8919c6600004e224e24d9600000d4dc248e84d800013889388f06e0000399709226c7c00005c278fa469880000b8489d09b3100001709e449086200003977087a6c9600004f20ee14d9b80000b33e9a89b3700001ccc456e786e0000353709e491360000733136b9e1b80000ec731f49b3700001709bc491a6e00003997099a6cdc000055e7912741b80000b854a788d3100001a9b8491363e0000399347e9e0dc00006a6e0fa4d92c0000b84f1fa8d3100001cc9e400f06e000038788b84f0dc000058224e84d9a80000d5dc2a53c3c00001ccb8542789b00002e13c89218c400006d311709e1b80000b34f2249b3100001c59e449365800002e13489234c40000732b73c741b80000b84d2248e3700001beb84c9366e000038b3c891e0dc00006f2e13c5c9b80000b7449d0b92580001669a448f06e0000399549e1e0dc00005c2a5344d9b80000e6622e1343700001ccae4f1366e00003993c7e9f8dc0000732cd509e26c00009cc49d078370000189b84d11a6e00002cd347d26cdc0000626e1344d9880000b34f2249b3200001ccc15c2786e0000311707d3a0a2000000353709226c0000e95c224e85d00001ccb8491366e00002e1237426c7c000073301709e1b80000e5dc2249b2580001a9b8556789b00002cd347ea6cdc000073278fd3b1b80000b8489d09b1f00001a9b8491366e00002c924893a0dc00005c248fc7426c0000b843dd09b25800013884ba1365800002c93c893a0dc00006771170a41b80000adcf20ae83700001ccb3491366e000027109741e0dc00007337f70921b80000cedc2249b3500001709e4491a65000024f127426cd400007337f709e1b80000e66aee1244d8000138893a1366a0000001ccadcf0dc000071a4f124d9b80000ec43dd09b258000187b84d11a6e00002e13c892d8b4000073278f93c1b80000adcf224e837000016e893a1344b000037d709e1b8b400006aee1529126c0000e661ae13c3700001ccad4f11a6e000033b5b9e448dc000059a68c14d9b80000df5c2788d370000170ab4d11a6e00002e1057419ca600006fae13c4d9880000b855a689b3100001cc9e3f4f062000033b708926ca2000049e24e8499a80000b83e9d09b27000019d9e3f4f06e
  | 5 => 0xd65c279124d9b801709e43dd07837002e13c89395366e005c27912742a8dc00b8521f4e84d9b80170afcf1d06e21002c13c893a0f06e0068ee1127426ca200b84f224dc4d9b801709e4497a5a19802f33c893a0f06e007764f1272a6cdc00e2dc279124d9b80199b8449d09b37002e13c89234dc27005c2cd348926cdc00cedc290fa4d9b801ccb8552789b37002db3c893a1366e005c2ab127426c9600e65c279123b1b80187b84f1a89b37002e1127426cdc4c005c279123c1b86400b84f224e83b9b801a1b8449d078370036989b84f0dc42005ee78fd741e0dc00e65d679124d9b801b19e449ae9b370039987b84f1366e00732e13c87a6cdc00b84f224e83c1a80188b84f1d06e21002e1509e449d078005c273127426cdc00b5cf224e8370ac01709e441d09b37002e13c893a1226e006ba79127e9e0dc00b8499f4e84d9b801ccc45c278fa370036d9fb8448dc2b005c2a53c7426c7c00b84f2249b370b801709e449ea9b370039970ab491366e000035370ab4f13600d0dc224d44d9b801ccb84d1829b3700399709e30d366e00732e1569e26cdc00cfdc224e83c1b801ccd0dc2249b37002e13c893a1366500732f73c7ea6cdc00b84f224f74d9b801709e449d094370033b708926cdc4b005c2791272a4cdc00cb5c279124d9b801ccb84f2249b3500399669e448ec6e005e678fd7426cdc00e65c2a13c8926c0000b84d2248d37002792e893a0f06e0076347127426cdc00ae4f224e83c1b801709e449366215803a99db8449366e0078ae112742e49600b84f24ce84d8f801d4b8449d06729802e13c893a0fe6e005c279127426ce400005c269124d98801ceb84f2249b310035370ab4f1366e005c2ad3c7e3a13600ec4f224e8489b8019fb8449a89b37002e13c82ba0f06e0068ee1126fa6cdc00b84f224e8401b801da9e425d09b2c003a97095c49d06e007333f708926cdc00c54f224e83c1b80170afcf1d06e1f802933c893a0f06e00732d33c8926cdc00b84f224e8501b801d4b84f2246e19803193c893a0f06e005ba79127426cdc00b84f224e83a9b801ccb355a789b37003b53c84ba0f06e005c279127826cdc00b84f224e83c1440170a7cf224e84d80399709e4ad366e005c2791274270dc00e657279124d9b801b6b84f2246e158035b709e448dc2b005c269124d9b8c400b84f224e82d15401beb84f1d09b37002df3c893a1366e007335770ab4f13600b84e212e84d9b801cc9e3f5d07837002e124893a0f06e005c279127526cdc00b854a78d74d9b801da9e449d09b3500399709e415366e005c279127426c9e00b8449f4e85c9b80187ad4f1d09b3700399709e448f062005c27912741e0dc00e65c278c04d9b8016e9e449d09b25803b927893a1366e005c2791274288dc00b84f1f4e84d94401709b449d09b37003bb27893a0f06e00676e1126a26cdc00b84f224e84b1b801ccb84f2249b288027938893a1365800772e1127426c9600cedc279123c1b8015b9e449d09b370027927893a0f06e0068ee11272a6cdc00e65c278fa469b801709e471d09b37003997092449366e004f27112741e0dc00e65c278f94d9b801ccb84f1f49b31002d73c893a0f06e005c27912742bcf000e55c279124d9b801709e449bc7837002e13c893a11a62005c27912741f0dc009e4a624e83c1b801709a449ae9b37002e13c893a11c6e0076279127426cb000e65c279124d9b801709e449d0b92d0034f709e448dc2b005c279127423cdc00004f212e83c1b8019eb8449d0783700399679e449366e0073313709e1e0dc00d94f224d73c1b80187b84f1366e13803bbcc93c49366e00726e13c86a6cdc00b84d624e84d9b801d89e449d07837002cd3c893a0f06e00732e1378926cdc00e65c2a53c4d98801709e435d09b35002e1529e3a1366e006aee13c893593600e6622e13c741b801af9e449d09b3700353709e449086e00732e13c7ea34dc00b857a7912741b801709e491d09b1f002e11287ba1364b006d2e13c89234dc00e65c278bf4d9b801a9b84f2249b37002e13c89389366e00732e14b9e26cdc00e65c278fd4d98801ccb5cf2249b37003b538893a13658005b279127426cdc00b84f224df3c1b801707d3a1364b1f002e1487dba1366e00626e13c74234dc00e65c27912431b801669e449a89b37003b538893a0f06e0059a78fa7426cdc00cedc278fd4d9b801d8e64f2249b3700399669e449366e005c279124d9b86200b84f224e8509b801ccb84f2249b3180399709e3f1366e005c279027426cdc00e65c26912469b801709e449d0783300353709e449364b0078ae112742689600b857678e83c1b8016a9e449d09b3700399709a4493662005c269127426cdc00b84f2249b370d401709e449d07a37002e13c892ccdc2b00626b93c741b88400e65c27912499b801a4b84f2249b37002e1127d3a13667006d313709e26cdc00cedc269124d9b801709e449366e19802e13c8936d366e006aee1529e3a13600b84f224eb4d9b80000b7449d09b25802e13c893a0dc2d005c237127426cdc00b859a79124d9880000b83e9d09b28802dd3c893a0ee6e006b2e13c891e0dc00b84f224e53c1b80170a43e9d078370000138893a1365800626e13c893a0ce00e65c2791d4d9b8016b9e449d06e2980001beb84f1366e0073313709a26cdc00b854e79127426c015a9e449d09b3700001cc9e3f4f06e000027112741e0dc00e6606e13c4d9b801669a449d09b37002e13c863a1366e005c2790d7426cdc009e449fae83c1b801ccb84f22490370039970ae4f1366e005ba24e84d9b89600b84d2249b469b801ccb84f1828d37002e0fa7426cdc51005c279125b26cdc00e949e24e84d9b801da9e449d09337003bb2786ba1366e005c27912741e4dc00c4dc278e83710801709e449d0bb2d00271127426cdc5800732e1487d26cdc00e65c278c14d988017d9e449d09b37002e1127426cdc560068ee1448926cdc00c84f224e83c1b8017091c49d09b37002e13c891e0dc2e00002e1247426c7c00b84f224e84d9ac0188b84f20ae837002e13c893a1726e0061ee13c741b8b400c25c27912741b801a6b84f2249b370039970a4cf1366e0074ee112741b8a600b34f269124d9b80000b84f2248d31003477089351366e00732e1569e1e0dc00b848a24e84d9b80170aacf1d09b1f002e13c963a1366e0049e24e84d9609600b84f21ee84d1b80187b84f1d08d37002e13c893a17a67005c279127425cdc00b84f224e84c9b801719e449d09b3700399709e365366e0049e24e83c1b896000073311709e1b80170923a1366e1f003b370893a1364b00732e14260a6cdc00b84f2248d371880188b84f224e837002e13c86ba1266e007627912742e4dc00d4dc2ad3c8926c0170ab4f1d09b3100399709e4493665005c27912431b84e00b850224e84d9b8019dc45c2791237002dd3c893a0f06e005c279127626cdc00b34f2249b3709c01709e449d09537002bf3c7eba1366e005c27912741ecdc00b44f224e84d9b801709e449d0bb2b802e13c8926cdc34005c2790a7426cdc00e65c279124d9c801beb84f17a9b37002e53c893a0f06e00752e105741b8a600d5dc279124d89c01709e415d09b33802e13c89385366e004f212e84d9e0dc00edcf224e83c1b801d0b84f2248d37002e14c9e3a1366e005727912741b8b400b84f212e84d9b8017093c49d09b3500001abb854a789b0059679127426cdc00e65c27912501b801709e449cc9b37002e13c892c1362700732dd3c8926cdc00b8511f4e84d9b801e2b843dd09b25802e13c8935d3662005c2790d72a6cdc00c3dc278e83710801709e481d09b370039970ab4d1366e00732e13c8b26cdc00b84f224e8561b801709e445d09b37002e13c893a1466e0068ee1348926cdc00d75ee78fd4d9b801709e449d09b37802e15b9e449d06e00736e1348926cdc00ea5c224e83714c01abb84f2248613802e13c893a13667005c2a142893a136000059a69124d9b801ccb84f2247837003b13c89385366e006aee1529e26cdc00d75c27912441b801709e421d09b37002e13c893a14c6e00732e1368926cdc00e1dc279054d9b80194b84f2249b3700399709e4492c6e006c279126ba6cdc00c74f224e83c1b801d4b8449d06e2a802e13c89391366e005c2a53c741e0dc00b84f224e84d98401dde65c1f49b37003993c93c48f06e00752d712741b8a600b5cf224e84d99c017b9e3f5d07e3700353709e448f06e005c27912711e0dc00b84f224e8541b801709e449d09a3700353709e449362700732e13c7d26cdc00e65c279124698801709e449d08d370034770893a1726e005c2791274248dc00e65c27912471b801aab84f2249b1380399709e4491e6e005c2791271258dc00e5dc2790f4d9b801da9e449d09b2c002e13c893a13662006ce7912741e0dc00b855278e84d8f801709e449d09b27002e1529e351366e00622e1487d3a0dc00e65c26b124d9b801ccb34f22478370035b709e448dc28004f22509741e0dc00e1dc279124d9b801ccb854a789b37003b53c893a0f06e00732e13c90a6cdc00ea61ee13c741b801a9b84f1f49b37002e13c893a1344b0073278fd4d9e0dc00e6626e13c3716801709a449d0783700271127426cf06e005c224fa7426cd400df5c2789b370cc01d4b8449be6e29802e13c8937d3667005727912741b88400e65c278fd4d9b801709e451d09b37002e13c893a15a6e005c271127426cdc00da5c279124d9b801709e449d07d370039970a84f1829b0073313709e234dc00b855a48e84d8f80170a33e9d09b37002e13c891e0dc3300732cd3c7d26cdc00e65c2a13c7426c01669e449d08d370039989b84f13662005c2ad3c7426c7c00c2cf224e83c1b801ccb857e789b3700399709e499366e0059a79127426cc400d4dc278fd4d9b80170a1449d09b370031b3c893a1366e005c27912742c8dc00d75c279124d9b801ccb84d2249b37002e13c893a13664005c27912742f4b400b84f206e84d9b801709e449368d31002e13c893a1605a005c27912741b840009e449d0d14d9b801e2b8449d09b25802b73c893e9d06e007624f127426cdc00b852a78e84d9b801ccb34f1fa9b37002e13c86ba0f06e0076271127426cdc00e657278e84d9b801ccc45c2789b37002e13c893a136690074a4f12741e0dc00b84f224e84d94001709a3f5d09b37002e1127426cdc460067f0f707426cdc00b84f224e85d26c01709e449d07e37002e13c893a0ce2b005c224fa7426ca200c4dc27905741b801b6b84f2248d37002e13c8aba1366e00752b93c893a0dc00b84ee24e84d9b801aeb34f2249b3700399669a449366e006fae13c8926cdc009e3f5f4e83c1b801709e449d09d37003477089350f06e0068ee1127426cce00e65c2790d4d9b801709d449d09b37003993c893f4f06e005c279017426cdc00b84f224e85e16801c1b84f2249b37002e13c8926cdc2f0078bb1127426c9600b84f20ee84d9b801a0b8449d09b37002ef3c7eba1366e0068ee1126aa6cdc00e6626e13c3710801709e449d08b37002e13c85ba1366e00732e13c60a6cdc00e65c248e84d9b801ccc84f224783700397709e449366e00732e13c892e4dc00b849224e84d8f8013c893a1967837003a370893a1366e007330f709e234dc00cedc291124d9b801709e449d08c37002e13c8939d366e005c27912741d8dc00b84f224e8439b801cfb34f2249b37002e13c893a1364d005c28f127426c9600bacf224e84d9b80187b84f1d09b37003bb60893a1366e00732e13c9226cdc00c456e7912741b801b7b84f2249b37002bf3c7eba0f06e00732e13c6226cdc00b854a44e84d9b801d2b8449d06e29802e13c87ba1366e0076279077426cdc00c4dae7912741b801d8893e9d09b37003653c8935d166e006d2e13c891b85600b84ce24e84d9b801ccb83e9366e2580399c0b84f1366e006aee13c891e04e00e659a78c14d9b801ccc45c27912370039970ab4f11a6e0075399707d26cdc00b84f212e83c1b801709e449726e188027912803a0f06e005c224fa6fa6cdc00e65c2ad3c4d98801ccb8502249b37002e13c8926cdc320070ae13c8926cdc00d959a79124d9b801c7b84f2249b370034370893a1366e000039970a84f13600b84f226e84d9b8017b9e3f5d09b37002e13c87ba1364b005e279127426cdc00e65c278fb4d9b801709e425d0963700393709e449366e007539989b84f0dc00e65a279124d9b80000b34f2249b31002e13c893a1366a0059a7912741d8dc00b854279127426c01708bc49d09b37002e1348926cdc27005c2791274220dc00eec9e24e84d9a801cab84f2129b37002e13c893a0f067005c279127426cd800b84f2246e300ac0170a94f1366e15802e13c893a1486e00732e13c84a6cdc00e35c279124d9b8016e9e449d09a370027927893a1366a0073278fd6ba6cdc00e65c2a13c4d9b801abb854a789b138033f70893a1366e005ae7912742f4dc00e65c29b3c4d9b80000e6572789b37002e13c8938d366e005a679127426cdc00b8515f4e84d9b801549e449d07837002cd3c8926cdc62006cb43126ba6cdc00d5dc2a53c8926c015c9e449d09b37003a570893a0dc5200732e13c892b0dc009e449fae83f1b801a2b8449d09b37002e1127d395366e00732e0fa6a26cdc00b84f212e24d9b801abb84f2249b31003b13c893a1366a007539970891b8a600e65c279124d99c01ccb84f1f47837002e13c833a1366e005da7912741e0dc00e6616e13c4d9b801ae9e449ae9b37002e13c82ba1366e005ea78fd7426cdc00c95c279124d9b801da9e449d0782c002e13c893a0f062005c269124d9b85600db61ee13c4d9b801709e449d08537002e16e893a1364b00732e13c7f26cdc00e65c278ff4d9b801709e449d0933500305709e449d06e0076a791274258b000b84e224e84d96001709e449d09b2880001ccb8491366e005c231127426cdc00b84f224e94d9b801709e449d089370031f3c893a0f06e005c279126a234dc00e6626b93c4d9b801ccb84f2249a37002e13c7d3a11a6e00732e13c7e9e0dc00ac4f224e84d9b8016b9e415d09b37002e124893a1366e005c27112741e0dc00e65c27912469b801ccb8556789b3700369709e448f06e005c279126a26cc400c05c27912741b801709e449d08437002e13c7d3a13662004f1fae83c1b87c00cfdc224df4d9b801b09e449d07837002e13c893a13c6e005c27912742e0dc00ed73279124d96001ccb84f2249b31002e13c893a1366e005c2711274258dc00f15ba24e84d92c01679e449d09b37003bb9db8449366e005c2ad3c741e07c00e65c2bf3c3c1b801709e449e49b37003bb27893a1366e00002e10f7426c9600ed73279123c1b801709bc49d09b37002e142893a0f06e00676e13c8926cdc00b854a78e84d98801dd9c449d09b370035d709e448f06e005c279127426cd000b84f224e83394c01ccb84d2247837003437089395366e005c27903741e0dc00da5c278fa4d9b801ccb84f25a9b3700353709e449366200732e1388926cdc00ed4f224e24d96001709e415be9b37002e13c7eba13662006a6e1569e3a13600b84f224e54d9a8016b9e449d09b37002e13c893a15e9b0078ae112741e09600b84f224de4d9b801709e449c09b3700391709e449366e005c279127726cdc00b84f21ce84d9b8019eb8449d09b37003b53c89388f06e000024f127426cd400e659a7912469b801bfb849224e8370039989b84f1366e005c2791274218dc00b84f224e8451b801ccb855a789b1f003653c8935d366e005c21ee84d9b89600d75c278fa4d9b801ccb34f2249b31003b13c893a1366e0059a79127426cdc00e65c268fa4d9b801ccb850a249b37002e13c893a13663005c2691274234dc00dfdc27912741b801abb849224e84d8033170893a1366e005c27912742acdc00b84f224e85d1e001709c449c49b37002791274314f06e005c27912371686600e65c279124d99001ccb84f224bd2d0034770893a1366a005c269127426cc400b850624e84d9b801e2e65c2249b25800015b9e449d06e005c279126fa6cdc00d4dc2ad3c4d8f801709e449d09337002e13c893a10c4b0049e24e84d9b8d400dcdc279124d9b8013c893e5d078370036b709e448dc2b007764f127424cdc00e65c268fd4d9b801709e449d0a937002e13c9a4491a6e005c27912741b85800e65c278c13c1b801ccb84f1ac9b3700399709e448fc6e005c279127426ccc00e6626cd3c4d9b801d99e449d09b2c002e13c893a17267005c279047426cdc009e49e24e8499b801709e4d2249b31002e15d9e3a1366e005c27905741b85600e65c279004d9b8016b9e449be9b37002dd3c87ba1366e005c279126ea6cdc00b84f24ae84d9b801b6c3dc2786e15802e1487d3a13651007667912741e0dc00e9dc224e84d92c017e9e449d09b37003a370893a0f06e005c2791274260dc00b84f224e8419b801709e449d09037003a970893a1046e005c279127426cda00b851df4e84d9b80187b84f1d0783700399709e449166e
  | 6 => 0x2e13c98c49d09b376aee13c893a1364b005c2791272a6cdc00b8521f4e84d9bbb9709e449d09b37002e13c4d9b8602eb84f224e84d9b811709e449d09b3712bbb709e449d078375c27912741b8842be65c2791260a6cdc00b83a1366e1807bbd709e449d09b375c2791274321366ed5dc2791274218dd709e449d0d44d9bba9709e449be9b375c27912742ecf06eb84f224e84da08dd70a8cf224e84d9bae13c893a19c9b37732e13c893a1366eb84f224e84d9b839709e449d078370fae13c893a0f06e0b5c279127426c7c27b84f224e83c1b8b5e3b84f224e84d9bae1549e449d09b375c27912742f1366eb84f224e83c1b88b87b84f224e84d9bbbbccb84f2249b375c279127426d026e005c279124d9b85d709e449d09b3703b53709e449d09b375c2791274389366eb84f2250f7426cdd76b84f224e84d9b80170893a1366e0f6aae13c893a1366ec45c279127d3a0dc00b84f224e8649bae13c7d3a1366e1f76ae13c893a1365800732e1569e26cdd70ab49224e84d9bb99709e449366e1f732e13c8926cdc16e65c279124d9b8b5709e449dee84d9bb99669e449d09b375c279127426cdc17b84f224e861a6cdddab84f224e83c1bae1569e449d09b375ee79127eba1366ee65c279124d9b88b8fb84f224e84d9bb99709e449368d375c27912742f9366ef15c2791274268dddab84f224e84b1bba9709e449d06e15e1ee13c7426cdc2bdb5c27912741e0dda9b84f2249b370fae13c893a1369b376b6e13c893a0f06eb84f1fae84d9b87c00b84f1d078370c001ccb84f224c8376c2e13c893a1366ed1dc224e84d9b897709e449d09b399bae13c893a1366e09dc279127426cdc33eef6a79127426cdd709e449d0d84d9bbad709e449d09b375c28d3c893a1366eea68ee1127426cdc009e449d0c83705ae13c893a0f06e2bdc279127426cdc07ed732e13c8926cdc00b74f224e84d9bae13c8935d366e13f86e13c893a1366e005c2249b371143d70b14f224e84d9bae13c9a449d09b370036d709e448dc2b005c279127433591ccdb5c279124d9bae13c95c49d09b3700399709e26cdc30b84f224e84da18dd709e449d06e2d14ee13c893a0f06e215c279127426cdc0fd5dc2ad3c893a137dab84f224e24d9b801709e449d0783700278e84d9b86016b84f224e84d9b861bab84f224e84d9bae13c89415d09b37002e13c893a12c6eb84f224e86026cdd709e449d0c54d9bae13c893a1a09b375c279127426cdc3c005c278e866a6c619fb8449d09b370aee13c893a1366e2c0027927893a0f06ee95c279127426cddddb84f21ae84d9bae13c893a13693375c279127426cdc11b84f1f4e84d9b885e0b84f224e84d9bb99709e449366e2168ee11274351366e00732e13c8926cdd709e449d09b3709ee13c893a1366e10e8ee13c893a0f06eb84f224f97426cdd3c93c49d09b37162e13c893a1366e0200279127426cdc16b84f224e84d9b80b709e449d09b37152e13c89449d09b3762ee13c893a1366eb84f224e84d9b86f97b84f224e84d9bae13c893a1365825deee13c893a0f06e005c2a53c7426cdd89b84f224e83c1bae13c893a1366e2f5c279127426cdc29005c279123c1b88a00b84f224e866a6ee13c893a0f06e0f00353709e449366e005c279127126cdd709e449d0783712fb3709e449d09b375c279127426cdc2ad1dc279126a26cdd709e449d0ae4d9bae13c893a1366e1cf52e13c893a0f06eb84f224e85fa6cddccd1dc279124d9bae13c893a1366e085c2973c893a1366ee6f32e13c8926cdc00e659a79124d9bb997bb84f2249b3773313709e449366eb84f224e84d9b85770b04f224e84d9bae13c893a19a9b375c27912741e0dc3f005c269127426cddabb84f224e83c1bb99709e449366e0f5e6e13c893a1366ee75c279127426cdd709e449f8e84d9bae13c893a13e9b376aee13c893a13627e65c279124d9b896009e449366e2285bbf709e449d09b3775399709e449366eb84f224e84d9b88000b84f2249b370cee13c893a17a78375eee13c7eba1366e005c2791266a6c8be2b84f21ee84d9bae13c893c5d09b37792e13c893a1366ed75c279127ea6cddccd5dc279124d9bae13c893a1366e0edc2791274325366eb84f224e8641e0dd709e449d0d43c1bae13c893a1366e20dc2791d893a1366ee65c27912741e0dc00b84f21ae84d9bb99709e4497a9b3700279127eba0f06eb84f224e84d9b8bbb2b84f224e8459bae13c893a1aa9b37606e13c893a1366eb84f224e84d9c4dd70a2cf224e84d9bae13c893e1d09b3700313709e3a0dc42b84f25d127426cdd70ae4f224e84d9b801909e449d078375c27d3c893a1366ee65c279126426cddd4b84f224e83714c01709e449d0b937732e13c89351366eb852224fa7426cdd709e449d0ac3705b99709e3e9d09b375c279124d9b8602e005c224e83c1b83dcce65c279124d9bae13c893a1366e22003477089351366ec55c279127426cdd70a4cf224e84d9bb19709e449d09b376dae13c8926cdc2bed5c279097426cdc00b84f2249b37016e1569e449d078375c2873c893a1366ee65c278fd7426cdd709e449d0c24d9bae13c893a1b29b3700399708926cdc1eb84f224e84d9b805709e449d09b3c1bb69709e449d09b3700311709e449d06eb84f224e84d9b84770b84f224e84d9bae13c893a1366e0180224e84d9b83c16b84f224e84d9b837709e449d09b4b1bae142893a1829b375c279125ea6cdc33eedc24f127426cddccb855a79124d9ba7927893a1367837002e11274335361eb84f224e85c9b897aeb84f224e84d9bb99709a449d09b375c27927893a1366eb84f261127426cdd709e4e224e84d9b801abb84f2249b13dc2d73c893a1366eb84f253127426cdd709e449d0cc4d9bbc5709e449d09b37002e13c84ba1366ed95c279126ba6cdd709e449d078370c2e13c893a1366e30762e13c893a1366eb859a79127426cdd9ab84f224e84d9bae1429e449d09b375c2791274369366ee65c279348926cdd709e449dae84d9bae13c893a0f06e2c74ae13c893a0f06e005c27912742b0ddabb84f2249b3709fc5709e449d09b25803a970893a0dc53005c279127426ccfcfb84f224e84d9bae13c8b449d09b3700399709e448f06eb84f224e83c1b84fdab84e224e84d9bb99709e449366e180027912741e0dc16e65c278e860a6cdd709e449d0c64d9bb4370893a1ae9b375c279127426cdc53e65c279124d9b8b000b84f224e8669e001709e449d09a375c279127426cdc67b84f224d44d9b84e00e65c278fa4d9bb65709e449d09b37776e1127d3a1366e005c2791274234dd70a44f224e84d94799709e449366e13dc279127426cdc220076a79127426cb1709e449d09b3715401709e449d09b315c279127d3a1366eb84f224e86926cdc00e64f2249b3705b99709e449366e02f32e13c89449366eb851e79127426cdd70a94f1d09b3709c01da9e449d078375c27912741e0dc2bb84f224e8669e0dd9db84f224fa4d9bae13c8cc49d09b375c279127434d366eb852279127426cdc00e65c2791266a6ee13c893a1366e0adc279127a3a1366e00732e13c7ea6cdd70a94f224e84d9bae13c893a1366e06dc27921893a1366eda5c279124d9b885d4b84f224e84d99c01709c449d09b3764ee13c893a1366e9e449fae84d9e0dc009e449d0cd4d85801b4b84f2249b37626e13c893a0dc5aed4f224e84d9b8b1709e449d09b3718ae13c893f5d09b375c279127426ce86ec4dc278e84d9b88570a84f224e860a6ee13c89351366e15802e1569e3a1363ec84f224e84d9e0dd709e449d09b3712799709e449366e15802e142893a1366eb84f224e85ca6cdd90b84f224e84d9bb99709e4499a9b370035d709e449366e00732e1348926cddcee65c279124d9bae15f9e449d09b375c279127426cdc52005c27912742f4b5709e449d09b381bae13c893a19278375c27926893a1366eb84f224e84d9b87b709e449d09b3706001e2b8449d09b25df2e13c893a1366eeadc279127426cdd709e4a224e84d9bae13d9e449d09b37776e13c893a1366ae85c279127426cdda1b84f224e84d9bae13c893a14a9b375c2ad3c7426cdc3edc5c279127426cdd73b84f224e84d9bae13c893a1ae9b375c24f127426cdc4b005c27912741f8ddb5b84f224e84d9bae13c893a17a6e2d5c279127426cdc06c45c279127426cdd74b84f224e84d9bbc570893a1366e25ec6e13c893a1366eb84f224f67426cdd709e449d09b3702401709e45a249b3767ee13c893a1366eb84f224e84d9b84d709e449d0c74d9bae13c893a14e9b37646e13c893a1366eb84f224e84d9b85170b74f224e84d9bae13c893cdd09b375c2791286ba1366e005c279127422cdd709e449d0b14d9b801ccb84f1829b375cae13c893a1366ec4dc27912741b885709e449d0c14d9bae13c893a0f07837732e13c893a11a6eeddc279127426cdd709e47e24e84d9bae13f9e449d09b375eee13c893a0fc6eb85c27912741e0ddccb84f224e84d98ae13c893a1d09b3778add3c893a1366e0061ee13c7426cdd709e449d0ac4d9bae13c97c49d09b37002e13c87ba1366ecedc279127426cdd709e49e24e83c1bba970893a1366e29dc27924893a1366eeedc279127426cdda3b852224e84d9bb99709e4493678375c2791274311366ecadc279127426cdc00b84f1d0c8370c2e13c893a1769b375c2793c893a1366ef15c27912741e0dd70893e9d09b3712ee1619e449d09b37702e13c893a1366ec1dc279127426cddccc4dc278e84d9bae13c893a1366e1f0034370893a1366eea5c224fa7426cdd709e449d09b3705b653c893a1ae9b377767927893a1366eb84f224e84d9b8b400bdcf1fae84d9bb1d709e449d09b37796e13c893a1366e005c279127426cd5709e449d09b4d1bae13c8926cdc2b13f32e13c93c49366e005c2a13c893a137709e449d09b37116e13c893edd09b375c279127426d1a6eea626e13c893a0dd709e449d09b3706ae13c893a1be9b3778b99709e449366eb84f224e84d9b88f709e449d09b258f801709e449d0c8376cee13c893a1366eb84f224e84d9689600cfdc224e84d9bbb53c893a1367837696e13c893a1366ee65c2cd3c8926cdd709e44a12e84d9bae13c893a1366e065c279127426cdc6aed5c279127426cdd3c893f5d0d74d9bae1509e449d09b375c279127426cdc5bb84f224e83c1b8a770a6cf224e84d9b8015c9e449d09b375c279127426cdc0beedc279127424cdd709e4aa24e84d9bae13c893a1366e125c279127426cdc5fd95c27912741e0ddb6b84f224e84d9b8013c893a1586e0b5c279127426cdc12e7f32e13c8926cddadb84f224e84d9bae13c893a1366e00802e13c7426cdc30005c279057426cdd70893e9d0d44d9bba7709e449d09b375c279127d3a0f06ec2dc279127426cdd709e449d09b3715fa9709e449d0bd375c27912742f5365ab84f224e872a6cdc00b84f224e84d94799709e449366e29dc279127426cdc3ab84f224fe7426cdd709e46a24e84d9bae13c893fdd09b375dee13c893a1366e005c27912641b88b70a44f224e83c1b8017092449d09b3773365709e449366e00732e13c89234dd709e449d09b37002e13c893a1366e0ce26b93c893a1366eb84f224e84d9b885709e449fae83c1b801ccb84f2249b31002e13c893a1366ee65c279127d26cddddb84f224e54d9bae13c893a1366e1ddc2ab3c893a1366eb84f224e85a26cdd709e449d09b3f1bb4f709e449d09b375c279127426cdc51007764f127426cdd70a44f1f4e84d9bb21709e449d07837002e13c4d9b88a3000676e13c8926cddccb852279124d9bae15f9e449d078375c27912741e0dc52b84f224e84d9b85d709e449d09b37166e13c893a1366e1b5c279127426cdc25b84f224e84d9b815ddd1dc224e84d9bae13c7ebe9d09b37002d73c893a1366eea5c279057426cdd709e449d06e2d0af99709e449366e315c279127426cdc6ee65c279127ea6cddccb855a78e84d9bae13c893a1949b375c279127426cdc14b84f25b127426cdda3b84f224e84d9bae13c893a1368b370039989b84f1366e005c2791274218ddcdb84f224e84d9bae13c893a1366e24003653c8935d366ebfdc279127426cdd709e449d0cf4d9bae13c893a1ae7837003b13c893a1366e0059a79127426cddccc85c279124d9baf7709e449d09b375c2791e893a1366ec4dc279127426cdd70ab4f224e84d8fae13c893a1366e0f802e13c8926cdc45005c2791274314dd709e449d09b3707ae13c893a1366e25802e13c8937d366e005c279127424cdd709e449d0cb4d9bba9709e449d09b3774399709e449366eb84f224d76a26cdd709e449d0b34d9bae13c893a0f06e14732e13c8935d366edb5c27912741b857709e449d09b370e2e13c893a1366e1feaee13c893a1366eb84f224e84d9b887709e449d0c13c1b80170893a1906e0f5c2791274359366eea5ae79127426cdd709e449d09b37172e13c89401d09b3776279127426cdc4bb84f224e85ea6cdd709e449d0b04d9baf5709e449d09b375c2893c893a1366e
  | 7 => 0x5c2791274321366eb84f224e86a26cddccb84f224e84d9b80170893a1366e0f5c2ad3c893a1366e005c27912741e0dd709e449d09b370c2e13c893a1366e2c00399709e449366eb84f224e84d9b84e009e449d09b3705801709e449d0cd4ddc279127426cdc2bb84f224e866a6cdd709e449d09b3c1bae13c93c49d09b3778ae13c893a1366eb84f224e84d9b8a7b2b84f224e84d9bae13c893e9d09b375c2913c893a1366eb84f224fd7426cdd90b84f224e84d9bae13c893a1ae9b375c2791274305366eeedc279127426cdd709e449d09b370fae13c893a1366e0b5c279127426cdc5ab84f224e84d9b88a00b84f224e8641bbb5709e449d09b376dae13c893a1366e005c278e84d9b861709e449d09b3710801709e449d09b3768ee13c893a1366ebddc279127426cdd89b84f224e84d9b801709e449366e22dc279127426cdc1eb84f224e84d9b897d4b84f224e84d9bb57709e449d09b375c27912742f5366e
  | 8 => 0x2e13c893a1366e
  | _ => 0

def VT : Nat := 0xfffffffffffffffffffffffffffffffffffdffffffffffffffffdefffffffffffffffeedffffffffffffffcf3fffffffffffffffbff6ffffffffffffff75fffffffffffffffeffdffffffffffffffebfd6fffffffffffffebec4fffffffffffffdedbffffffffffffffd453ffffffffffffffd442dfffffffffffffc0516fffffffffffffc0404fffffffffffffbfff8ffffffffffffefffdfffffffffffffcbffd8ffffffffffffcbfec8ffffffffffffcabfd0ffffffffffffcabec0ffffffffffce3fffffffffffffffadbfffffffffffffff7b7ffffffffffffffef7fffffffffffffff8003ffffffffffffff8003ffeedfffffffff8003fcf3ffffffffff8003fbff6fffffffff8003f75fffffffffff8003effdffffffffff8003ebfd6fffffffff8003d453ffffffffff8003c0516fffffffff8003bfff8fffffffff8002fffdffffffffff8000bffd8fffffffff7ff77f9fffffffffff7ff43f9d8fffffffff00037f9fffffffffff0003771fffffffffff00027f9dffffffffff00003f9d8fffbfffbefefbfefbefffbfffbe8003fefbefff7feffdfff7fefbdfff7feffd8003fefbdffe3fefb8fce3befb8ffe3fefb8fce0bef98ffe3fefb88003befb8ffdbfff36ffffd8f36ffdbfff36fadbf8f36ffdbfff36fadbe8f16ffdbfff36fadbd0536ffdbfff36fadbc0516ffdbfff368003f8f36ffc3fef30f8c3b8f30ffc3fef308003b8f30ffb7fcfedf7b7fce2dffb7fcfedf7b7d442dffb7fcfed8003fce2dffb7fcfed00003c808ffa3fcfa8f4a3bce28ffa3fcfa88003bce28ff93fcf24f293f8e24ff93fcf248003f8e24ff7fbbeffef7fbbee0ff7fbbeffef7fbbec0ff7fbbeffef7fabec0ff7fbbeffef7ebbec0ff7fbbeffef7cbbec0ff7fbbeffef7cabec0ff7fbbeff8003bbee0ff7fbbeff8003abec0ff7fbbeff8000bbec0ff7dbbefffffdbbee0ff7dbbefffffdabec0ff7dbbefffffcbbec0ff63baeb8ec63baea0ff63baeb88003baea0ff5bbbe36ea5bb8e20ff5bbbe368003b8e20ff37b8eede737b8e20ff37b8eed8003b8e20feffffddffefbffddffefbffd9efefbded9efefbffd9efefbd451efefbffd9efefbcad96fefbffd9efefbc0516fefbffd9efef89ed98fee3fed98fce39ed98fedbffd16fadbd8d16fcffff9df7ce27f9dffcffff9df7ce03f9d8fcffff9df00027f9dffcffff9df00003f9d8fcfbff99e7ce25e99efcfbff99e7ce01e998fcebff99afce8bffdafcebff99a7ce03f9dafce3fe9987ce23e998fce3fe9987ce03e998fbdfff777fbdfe1777fbdfff777fbdfc0537fbdbff736fbdfc0736faffff5dfffffc75dffaffff5dffadbe75dffaffff5dffadbe35d6faffff5dffadbc451ffaffff5dffadbc0516faffff5df8003e75dffafbff59efadbc659efadbff516ffffc0516fadbff516fadbebfd6fadbff516fadbe0516fadbff516fadbd453ffadbff516fadbc0537fadbff516fadbc0516fadbff516fadbc0514fadbff516fadbc0404fadbff516fadb80510fadbff516fadac0516fadbff516fad880510fadbff516fad880400fadbff516f8c3c0516fadbff516f293c0516fadbff516ea5bc0516fadbff5168003c0516fadbff5167ad340116fadbff5167ad000110fadbff516000340116fac3fe510f8c380510fa93fc504f293c0404fa5bbb416ea5b80400f8ffff1df78c2671dff8ffff1df78c0231d0f8ffff1df0002671dff8dbff11678c240116f8dbff11678c000110f8dbff116000240116f8dbff116000000110f8cbff112f8c880512f8cbff11278c000112f7ff77fff77b7771fff7ff77fff77b7770edf7ff77fff77b75413ff7ff77fff77b75402df7ff77fff0003771fff7bf75feff7bff566ff7b774fed77b77402df7b774fed77b75402df7b774fed00037402df4ff779df74a2771dff4ff779df0002771dff2ff775df7293671dff2ff775df0003671dff2db77516729340116effeeffffef7eeffdfeffeeffffef7eefecdeffeeffffef7eebfd6effeeffffef7caffd8effeeffff8002effdfeffcefffffffceffdfef7eabeffef7eabec0ef7eabeffef7cabec0ef7cabefffffcabec0ef7cabeffef7febee7ef7cabeffef7cbfee9ef7cabeffef7cabfd2ef7cabeffef7cabec0ef7cabeffef7ca8e00ef7cabeffef7ca34c0ef7cabeffef7c8ac80ef7cabeffef7c80400ef7cabeffec60abec0ef7cabeffea58abec0ef7cabeffe734abec0ef7cabeff8000abec0ef7cabeff6f742b8c0ef7cabeff00002b8c0ef60aaeb8ec60aae80ef58abe36ea58a8e00ef34a8eede734a8e00ee78abc9eee788ac80ecfeef9df6c626f9dfecfeef9df00026f9dfec7cab8df6c602b8c0eafeef5dfea5ae75dfeadaef516ea5ac0516ea7cab4dfea58a34c0ea58ab416ea5880400e7fe67fff6736671dfe7fe67fff0002671dfe77c23eff6734230c0e77c23eff673400000e77c23eff0000230c0d0ff771df1083771ffd0ff771df0003771ffc8feef1df884aeffdfc8fcef1dffffceffdfc5fe67bff05267fbffc5fe67bff00027fbffc57c23aff05242bac0c3fe677ff831fe77ffc3fc677ffffffe77ffc37c236ffef7ca36c0c37c236ff831ca36c0c0fe671df7ffe671dfc0fe671df0003671ffc0fe671df0002771ffc0fe671df00026fbdfc0fe671df0002671dfc0fe671df0002671dec0fe671df0002671ddc0fe671df0002670cdc0fe671df00026411fc0fe671df0002631d6c0fe671df0002630c4c0fe671df0002471dfc0fe671df00024619fc0fe671df00024411fc0fe671df00024400dc0fe671df000240116c0fe671df0002271d8c0fe671df0000271d8c0fe671df0000270c8c0fe671df0000231d0c0fc671df0002671dfc0fc671df0000671dfc0fa6719e00024619ec0e266198000226198c0da67116000260116c0da67116000240116c0b6641cd00026400dc07e230df0002230c0c07c230df0000230c0c05823016000000000bf83fcf209083fcf3fbf83fcf208003fcf3fbf4bbbe32884bbbff2bf4bbbe328003bbff2bf49bbe32fffdbbff2bf27b8ee98527bfee9bf27b8ee98003bfee9bf1fb9e67831ff9e67bf1fb9e678003f9e67bf1db9e67fffff9e67bf0bb9e22800bb9e62bf03b8e20ffffb8e20bf03b8e208003f8e27bf03b8e208003bce29bf03b8e208003bbee0bf03b8e208003b8f32bf03b8e208003b8e20bf03b8e208003b8e00bf03b8e208003b0420bf03b8e208003a8e00bf03b8e20800398e20bf03b8e20800398c20bf03b8e20800390420bf03b8e20800380400bf03b8e208002b8e00bf03b8e208000b8e00bf03b8e208000a8e00bf03b8e20000338820bf01b8e208003b8e20bf01b8e208001b8e20be03b8c00800398c00bc03b8800000238800ba03b84008003a0400ba03b8400800380400b70330e20000330020af02a8e208002a8e00af00a8e208000a8e00aa00a840080008040098cbff11298cbfffff98cbff11298cbc0516939f75767939ff577f8d6cabafb8d6cbfffb8b5cab6778b5febff78848ab0128848abfd28848ab0128848abec08848ab0128848805128800a80008000a8e00873c21eef873fffeef831c21667831fe1667831c21667831ca16408300206208003a0620821821406821bc04068048230120000231d2801c210470002610478008210028008a16428002200000002200008002200000002000008000200000000200007ffddfffffffddffff7ff7deffd7ff75e9bd7ff7deffd7ff75e8ad7ff7deffd7ff75413d7ff7deffd7ff75402d7ff7deffd7ff41e9987ff7deffd7ff4001107ff7deffd7ff4000007ff7deffd00035e9bd7ff7deffd00001e9987fe3defb8fffd9efb87fe3defb87ce31e9b87fe3defb87ce01e9987fb7dcfedffffdce2d7fb7dcfed77b75c82d7fb7dcfed77b75402d7ef3ded9c7ef35e99c7ef3ded9c7ef01e9987de7debf97de43fbf97de7debf97de43fbd87de7debf97de41e9b97de3debb87de41ebb87de3debb87ce03ebb87cffdf9df7ffc5f9df7cffdf9df7ffc1f9d87cf7de9dd7ce25e99d7cf7de9dd7ce01e9987cebdf99a7ce81f9da7ce7de9d97de41f9d97ce7de9d97ce03f9d97ce3de9987ffc1e9987ce3de9987ce35e9bf7ce3de9987ce03fbd87ce3de9987ce01e9b97ce3de9987ce01e99a7ce3de9987ce01e9987ce3de9987ce01e8887ce3de9987ce01c9187ce3de9987ce01a9907ce3de9987ce0161987ce3de9987ce0141187ce3de9987ce0140087ce3de9987ce00e9987ce3de9987ce00a9907ce3de9987ce00a8807ce3de9987ce0001107ce3de99878c01e9987ce3de99874a01e9987ce3de9986c601e9987ce3de99800001e9987cc3de9107ce0189107cc3de91078c0189107cc3de91078c0101107cc3de91078c0089107cc3de9100000189107ca3dc9887ce01c8087ca3dc98874a01c8087ca3dc98874a0140087ca3dc98800001c8087c83dc9007080188007c639a8986c601a8807ad3de5147ad3401147ad3de5147ad00011078e3de1987ce00619878e3de19878c00619878e3de19878c00411878e3de19878c00219078e3de19800000619878c3de11078c01411878c3de11078c00a99078c3de11078c00011078c3de11078c00000078c3de1100000001107883dc10070800000077ff57fff7fff571ff77f756ffd77b7561bd77b754fed7fff5402d77b754fed77b77faed77b754fed77b75413f77b754fed77b75402f77b754fed77b75402d77b754fed77b75400c77b754fed77b75002477b754fed77b74400d77b754fed77b74000477b754fed77b71402877b754fed77b65400d77b754fed77b41400877b754fed77b40000077b754fed74a35402d77b754fed72935402d77b754fed67375402d77b754fed00035402d77b554fed77b55402d77a354fa874a314028779354f24729350024773710eed67371002076b354d8c76b35400c74e35699874a01619874b7549cd74a25400d74a35498874a01400872b7545cd72934400d7293545047293400047083541007080000006f7c8beffef7c8bec06f748aefd6f740a8806ce2ce9986c600e9986c608a8986c600a88068408a01068400000067b644fed67364400d67b644fed67364000467b644fed67340400867b644fed00024400d67b444fed77b44400d677c03eff6f7c030c0673400eed67340000064200088864200000062100040462100000050ff571df7fff571ff45fc47bff7ffc7fbff457c03aff6f7c2bac040fc471df7ffc471df40fc471df0000471df40f6461dd00024619d40e24619800000619840e0461987ce00619840d8471167ad84011640c24611000000011040b6441cd00024400d40b4441cd77b44400d40a244188000004008409244104000240004407c030df6f7c030c04060020980000020804034000cd0000000003f83dcf20ffffdcf3f3f2598ee9fffdbfee93f0398e20800398e203f0398e20800198e203f0398e200003188203f0398e200003100203f0398e200000188003f0198e20fffd98e203f0198e208001b8e203f0198e20800198e203c83dc9007ce01c9183c83dc90010801c9183c03988000000188003c01988007ce0188003a0198400fad980400380398000000000000370310e20000310020370110e2077b5100203403108000000100003203104000003000002f0088e20ef7c88e002c0088800000008800270000e2000000000018c3de11018c01e99815a754be915a77fbff10835410010835413f10835410010835402d10835410010834011610835410010801411810031000000031002010011000010811002008408a01008400a990080088000884888e00052400ae905243fae9052400ae905242bac0052400ae9052414029050000a20052418a20050000a20000038a2004200088804201e888031400665031740025030000620831d8062001040026101042126100824410000024411f00804410010804411f0048030120848031d20024000c90524070c90024000c90000270c9001c01047031c410470002000000002000000002000000000000000000000007ffc0000000000000000034002700000000000002bac0000000000000014029000000000000000112000000000000000000

def S (s j : Nat) : List Nat :=
  (List.range (fld (LT s) 4 j)).map (fun t => fld VT 72 (fld (DT s) 9 (7 * j + t)))

def idx (s : Nat) (zs : List Nat) : Nat := bsr (HT s) 32 (hk zs) 11 0 (NN s)

def Z (s : Nat) := bar 36 S NN idx id [] s

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x0 : span (Z 2) 8 0 = true := by decide +kernel
theorem z2 : span (Z 2) 8 0 = true := h2x0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x0 : span (Z 3) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x8 : span (Z 3) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x16 : span (Z 3) 8 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x24 : span (Z 3) 8 24 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x32 : span (Z 3) 8 32 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x40 : span (Z 3) 8 40 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x48 : span (Z 3) 8 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x56 : span (Z 3) 8 56 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x64 : span (Z 3) 5 64 = true := by decide +kernel
theorem z3 : span (Z 3) 69 0 = true := (@span_join (Z 3) 32 0 37 (@span_join (Z 3) 16 0 16 (@span_join (Z 3) 8 0 8 h3x0 h3x8) (@span_join (Z 3) 8 16 8 h3x16 h3x24)) (@span_join (Z 3) 16 32 21 (@span_join (Z 3) 8 32 8 h3x32 h3x40) (@span_join (Z 3) 8 48 13 h3x48 (@span_join (Z 3) 8 56 5 h3x56 h3x64))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x0 : span (Z 4) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x8 : span (Z 4) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x16 : span (Z 4) 8 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x24 : span (Z 4) 8 24 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x32 : span (Z 4) 8 32 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x40 : span (Z 4) 8 40 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x48 : span (Z 4) 8 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x56 : span (Z 4) 8 56 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x64 : span (Z 4) 8 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x72 : span (Z 4) 8 72 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x80 : span (Z 4) 8 80 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x88 : span (Z 4) 8 88 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x96 : span (Z 4) 8 96 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x104 : span (Z 4) 8 104 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x112 : span (Z 4) 8 112 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x120 : span (Z 4) 8 120 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x128 : span (Z 4) 8 128 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x136 : span (Z 4) 8 136 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x144 : span (Z 4) 8 144 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x152 : span (Z 4) 8 152 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x160 : span (Z 4) 8 160 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x168 : span (Z 4) 8 168 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x176 : span (Z 4) 8 176 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x184 : span (Z 4) 8 184 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x192 : span (Z 4) 8 192 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x200 : span (Z 4) 8 200 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x208 : span (Z 4) 8 208 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x216 : span (Z 4) 8 216 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x224 : span (Z 4) 8 224 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x232 : span (Z 4) 8 232 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x240 : span (Z 4) 8 240 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x248 : span (Z 4) 8 248 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x256 : span (Z 4) 8 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x264 : span (Z 4) 8 264 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x272 : span (Z 4) 8 272 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x280 : span (Z 4) 8 280 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x288 : span (Z 4) 8 288 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x296 : span (Z 4) 4 296 = true := by decide +kernel
theorem z4 : span (Z 4) 300 0 = true := (@span_join (Z 4) 152 0 148 (@span_join (Z 4) 72 0 80 (@span_join (Z 4) 32 0 40 (@span_join (Z 4) 16 0 16 (@span_join (Z 4) 8 0 8 h4x0 h4x8) (@span_join (Z 4) 8 16 8 h4x16 h4x24)) (@span_join (Z 4) 16 32 24 (@span_join (Z 4) 8 32 8 h4x32 h4x40) (@span_join (Z 4) 8 48 16 h4x48 (@span_join (Z 4) 8 56 8 h4x56 h4x64)))) (@span_join (Z 4) 40 72 40 (@span_join (Z 4) 16 72 24 (@span_join (Z 4) 8 72 8 h4x72 h4x80) (@span_join (Z 4) 8 88 16 h4x88 (@span_join (Z 4) 8 96 8 h4x96 h4x104))) (@span_join (Z 4) 16 112 24 (@span_join (Z 4) 8 112 8 h4x112 h4x120) (@span_join (Z 4) 8 128 16 h4x128 (@span_join (Z 4) 8 136 8 h4x136 h4x144))))) (@span_join (Z 4) 72 152 76 (@span_join (Z 4) 32 152 40 (@span_join (Z 4) 16 152 16 (@span_join (Z 4) 8 152 8 h4x152 h4x160) (@span_join (Z 4) 8 168 8 h4x168 h4x176)) (@span_join (Z 4) 16 184 24 (@span_join (Z 4) 8 184 8 h4x184 h4x192) (@span_join (Z 4) 8 200 16 h4x200 (@span_join (Z 4) 8 208 8 h4x208 h4x216)))) (@span_join (Z 4) 40 224 36 (@span_join (Z 4) 16 224 24 (@span_join (Z 4) 8 224 8 h4x224 h4x232) (@span_join (Z 4) 8 240 16 h4x240 (@span_join (Z 4) 8 248 8 h4x248 h4x256))) (@span_join (Z 4) 16 264 20 (@span_join (Z 4) 8 264 8 h4x264 h4x272) (@span_join (Z 4) 8 280 12 h4x280 (@span_join (Z 4) 8 288 4 h4x288 h4x296))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x0 : span (Z 5) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x8 : span (Z 5) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x16 : span (Z 5) 8 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x24 : span (Z 5) 8 24 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x32 : span (Z 5) 8 32 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x40 : span (Z 5) 8 40 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x48 : span (Z 5) 8 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x56 : span (Z 5) 8 56 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x64 : span (Z 5) 8 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x72 : span (Z 5) 8 72 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x80 : span (Z 5) 8 80 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x88 : span (Z 5) 8 88 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x96 : span (Z 5) 8 96 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x104 : span (Z 5) 8 104 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x112 : span (Z 5) 8 112 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x120 : span (Z 5) 8 120 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x128 : span (Z 5) 8 128 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x136 : span (Z 5) 8 136 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x144 : span (Z 5) 8 144 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x152 : span (Z 5) 8 152 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x160 : span (Z 5) 8 160 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x168 : span (Z 5) 8 168 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x176 : span (Z 5) 8 176 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x184 : span (Z 5) 8 184 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x192 : span (Z 5) 8 192 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x200 : span (Z 5) 8 200 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x208 : span (Z 5) 8 208 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x216 : span (Z 5) 8 216 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x224 : span (Z 5) 8 224 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x232 : span (Z 5) 8 232 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x240 : span (Z 5) 8 240 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x248 : span (Z 5) 8 248 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x256 : span (Z 5) 8 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x264 : span (Z 5) 8 264 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x272 : span (Z 5) 8 272 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x280 : span (Z 5) 8 280 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x288 : span (Z 5) 8 288 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x296 : span (Z 5) 8 296 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x304 : span (Z 5) 8 304 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x312 : span (Z 5) 8 312 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x320 : span (Z 5) 8 320 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x328 : span (Z 5) 8 328 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x336 : span (Z 5) 8 336 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x344 : span (Z 5) 8 344 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x352 : span (Z 5) 8 352 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x360 : span (Z 5) 8 360 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x368 : span (Z 5) 8 368 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x376 : span (Z 5) 8 376 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x384 : span (Z 5) 8 384 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x392 : span (Z 5) 8 392 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x400 : span (Z 5) 8 400 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x408 : span (Z 5) 8 408 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x416 : span (Z 5) 8 416 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x424 : span (Z 5) 8 424 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x432 : span (Z 5) 8 432 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x440 : span (Z 5) 8 440 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x448 : span (Z 5) 8 448 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x456 : span (Z 5) 8 456 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x464 : span (Z 5) 8 464 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x472 : span (Z 5) 8 472 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x480 : span (Z 5) 8 480 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x488 : span (Z 5) 8 488 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x496 : span (Z 5) 8 496 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x504 : span (Z 5) 8 504 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x512 : span (Z 5) 8 512 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x520 : span (Z 5) 8 520 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x528 : span (Z 5) 8 528 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x536 : span (Z 5) 8 536 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x544 : span (Z 5) 8 544 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x552 : span (Z 5) 8 552 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x560 : span (Z 5) 8 560 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x568 : span (Z 5) 8 568 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x576 : span (Z 5) 8 576 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x584 : span (Z 5) 8 584 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x592 : span (Z 5) 8 592 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x600 : span (Z 5) 8 600 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x608 : span (Z 5) 8 608 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x616 : span (Z 5) 8 616 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x624 : span (Z 5) 8 624 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x632 : span (Z 5) 8 632 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x640 : span (Z 5) 8 640 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x648 : span (Z 5) 8 648 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x656 : span (Z 5) 8 656 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x664 : span (Z 5) 8 664 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x672 : span (Z 5) 8 672 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x680 : span (Z 5) 8 680 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x688 : span (Z 5) 8 688 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x696 : span (Z 5) 8 696 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x704 : span (Z 5) 8 704 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x712 : span (Z 5) 8 712 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x720 : span (Z 5) 8 720 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x728 : span (Z 5) 8 728 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x736 : span (Z 5) 8 736 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x744 : span (Z 5) 8 744 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x752 : span (Z 5) 8 752 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x760 : span (Z 5) 8 760 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x768 : span (Z 5) 8 768 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x776 : span (Z 5) 3 776 = true := by decide +kernel
theorem z5 : span (Z 5) 779 0 = true := (@span_join (Z 5) 392 0 387 (@span_join (Z 5) 192 0 200 (@span_join (Z 5) 96 0 96 (@span_join (Z 5) 48 0 48 (@span_join (Z 5) 24 0 24 (@span_join (Z 5) 8 0 16 h5x0 (@span_join (Z 5) 8 8 8 h5x8 h5x16)) (@span_join (Z 5) 8 24 16 h5x24 (@span_join (Z 5) 8 32 8 h5x32 h5x40))) (@span_join (Z 5) 24 48 24 (@span_join (Z 5) 8 48 16 h5x48 (@span_join (Z 5) 8 56 8 h5x56 h5x64)) (@span_join (Z 5) 8 72 16 h5x72 (@span_join (Z 5) 8 80 8 h5x80 h5x88)))) (@span_join (Z 5) 48 96 48 (@span_join (Z 5) 24 96 24 (@span_join (Z 5) 8 96 16 h5x96 (@span_join (Z 5) 8 104 8 h5x104 h5x112)) (@span_join (Z 5) 8 120 16 h5x120 (@span_join (Z 5) 8 128 8 h5x128 h5x136))) (@span_join (Z 5) 24 144 24 (@span_join (Z 5) 8 144 16 h5x144 (@span_join (Z 5) 8 152 8 h5x152 h5x160)) (@span_join (Z 5) 8 168 16 h5x168 (@span_join (Z 5) 8 176 8 h5x176 h5x184))))) (@span_join (Z 5) 96 192 104 (@span_join (Z 5) 48 192 48 (@span_join (Z 5) 24 192 24 (@span_join (Z 5) 8 192 16 h5x192 (@span_join (Z 5) 8 200 8 h5x200 h5x208)) (@span_join (Z 5) 8 216 16 h5x216 (@span_join (Z 5) 8 224 8 h5x224 h5x232))) (@span_join (Z 5) 24 240 24 (@span_join (Z 5) 8 240 16 h5x240 (@span_join (Z 5) 8 248 8 h5x248 h5x256)) (@span_join (Z 5) 8 264 16 h5x264 (@span_join (Z 5) 8 272 8 h5x272 h5x280)))) (@span_join (Z 5) 48 288 56 (@span_join (Z 5) 24 288 24 (@span_join (Z 5) 8 288 16 h5x288 (@span_join (Z 5) 8 296 8 h5x296 h5x304)) (@span_join (Z 5) 8 312 16 h5x312 (@span_join (Z 5) 8 320 8 h5x320 h5x328))) (@span_join (Z 5) 24 336 32 (@span_join (Z 5) 8 336 16 h5x336 (@span_join (Z 5) 8 344 8 h5x344 h5x352)) (@span_join (Z 5) 16 360 16 (@span_join (Z 5) 8 360 8 h5x360 h5x368) (@span_join (Z 5) 8 376 8 h5x376 h5x384)))))) (@span_join (Z 5) 192 392 195 (@span_join (Z 5) 96 392 96 (@span_join (Z 5) 48 392 48 (@span_join (Z 5) 24 392 24 (@span_join (Z 5) 8 392 16 h5x392 (@span_join (Z 5) 8 400 8 h5x400 h5x408)) (@span_join (Z 5) 8 416 16 h5x416 (@span_join (Z 5) 8 424 8 h5x424 h5x432))) (@span_join (Z 5) 24 440 24 (@span_join (Z 5) 8 440 16 h5x440 (@span_join (Z 5) 8 448 8 h5x448 h5x456)) (@span_join (Z 5) 8 464 16 h5x464 (@span_join (Z 5) 8 472 8 h5x472 h5x480)))) (@span_join (Z 5) 48 488 48 (@span_join (Z 5) 24 488 24 (@span_join (Z 5) 8 488 16 h5x488 (@span_join (Z 5) 8 496 8 h5x496 h5x504)) (@span_join (Z 5) 8 512 16 h5x512 (@span_join (Z 5) 8 520 8 h5x520 h5x528))) (@span_join (Z 5) 24 536 24 (@span_join (Z 5) 8 536 16 h5x536 (@span_join (Z 5) 8 544 8 h5x544 h5x552)) (@span_join (Z 5) 8 560 16 h5x560 (@span_join (Z 5) 8 568 8 h5x568 h5x576))))) (@span_join (Z 5) 96 584 99 (@span_join (Z 5) 48 584 48 (@span_join (Z 5) 24 584 24 (@span_join (Z 5) 8 584 16 h5x584 (@span_join (Z 5) 8 592 8 h5x592 h5x600)) (@span_join (Z 5) 8 608 16 h5x608 (@span_join (Z 5) 8 616 8 h5x616 h5x624))) (@span_join (Z 5) 24 632 24 (@span_join (Z 5) 8 632 16 h5x632 (@span_join (Z 5) 8 640 8 h5x640 h5x648)) (@span_join (Z 5) 8 656 16 h5x656 (@span_join (Z 5) 8 664 8 h5x664 h5x672)))) (@span_join (Z 5) 48 680 51 (@span_join (Z 5) 24 680 24 (@span_join (Z 5) 8 680 16 h5x680 (@span_join (Z 5) 8 688 8 h5x688 h5x696)) (@span_join (Z 5) 8 704 16 h5x704 (@span_join (Z 5) 8 712 8 h5x712 h5x720))) (@span_join (Z 5) 24 728 27 (@span_join (Z 5) 8 728 16 h5x728 (@span_join (Z 5) 8 736 8 h5x736 h5x744)) (@span_join (Z 5) 16 752 11 (@span_join (Z 5) 8 752 8 h5x752 h5x760) (@span_join (Z 5) 8 768 3 h5x768 h5x776)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x0 : span (Z 6) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x8 : span (Z 6) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x16 : span (Z 6) 8 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x24 : span (Z 6) 8 24 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x32 : span (Z 6) 8 32 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x40 : span (Z 6) 8 40 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x48 : span (Z 6) 8 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x56 : span (Z 6) 8 56 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x64 : span (Z 6) 8 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x72 : span (Z 6) 8 72 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x80 : span (Z 6) 8 80 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x88 : span (Z 6) 8 88 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x96 : span (Z 6) 8 96 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x104 : span (Z 6) 8 104 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x112 : span (Z 6) 8 112 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x120 : span (Z 6) 8 120 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x128 : span (Z 6) 8 128 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x136 : span (Z 6) 8 136 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x144 : span (Z 6) 8 144 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x152 : span (Z 6) 8 152 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x160 : span (Z 6) 8 160 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x168 : span (Z 6) 8 168 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x176 : span (Z 6) 8 176 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x184 : span (Z 6) 8 184 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x192 : span (Z 6) 8 192 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x200 : span (Z 6) 8 200 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x208 : span (Z 6) 8 208 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x216 : span (Z 6) 8 216 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x224 : span (Z 6) 8 224 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x232 : span (Z 6) 8 232 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x240 : span (Z 6) 8 240 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x248 : span (Z 6) 8 248 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x256 : span (Z 6) 8 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x264 : span (Z 6) 8 264 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x272 : span (Z 6) 8 272 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x280 : span (Z 6) 8 280 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x288 : span (Z 6) 8 288 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x296 : span (Z 6) 8 296 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x304 : span (Z 6) 8 304 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x312 : span (Z 6) 8 312 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x320 : span (Z 6) 8 320 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x328 : span (Z 6) 8 328 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x336 : span (Z 6) 8 336 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x344 : span (Z 6) 8 344 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x352 : span (Z 6) 8 352 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x360 : span (Z 6) 8 360 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x368 : span (Z 6) 8 368 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x376 : span (Z 6) 8 376 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x384 : span (Z 6) 8 384 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x392 : span (Z 6) 8 392 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x400 : span (Z 6) 8 400 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x408 : span (Z 6) 8 408 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x416 : span (Z 6) 8 416 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x424 : span (Z 6) 8 424 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x432 : span (Z 6) 8 432 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x440 : span (Z 6) 8 440 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x448 : span (Z 6) 8 448 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x456 : span (Z 6) 8 456 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x464 : span (Z 6) 8 464 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x472 : span (Z 6) 8 472 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x480 : span (Z 6) 8 480 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x488 : span (Z 6) 8 488 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x496 : span (Z 6) 8 496 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x504 : span (Z 6) 8 504 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x512 : span (Z 6) 8 512 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x520 : span (Z 6) 8 520 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x528 : span (Z 6) 8 528 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x536 : span (Z 6) 8 536 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x544 : span (Z 6) 8 544 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x552 : span (Z 6) 8 552 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x560 : span (Z 6) 8 560 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x568 : span (Z 6) 8 568 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x576 : span (Z 6) 8 576 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x584 : span (Z 6) 8 584 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x592 : span (Z 6) 6 592 = true := by decide +kernel
theorem z6 : span (Z 6) 598 0 = true := (@span_join (Z 6) 296 0 302 (@span_join (Z 6) 144 0 152 (@span_join (Z 6) 72 0 72 (@span_join (Z 6) 32 0 40 (@span_join (Z 6) 16 0 16 (@span_join (Z 6) 8 0 8 h6x0 h6x8) (@span_join (Z 6) 8 16 8 h6x16 h6x24)) (@span_join (Z 6) 16 32 24 (@span_join (Z 6) 8 32 8 h6x32 h6x40) (@span_join (Z 6) 8 48 16 h6x48 (@span_join (Z 6) 8 56 8 h6x56 h6x64)))) (@span_join (Z 6) 32 72 40 (@span_join (Z 6) 16 72 16 (@span_join (Z 6) 8 72 8 h6x72 h6x80) (@span_join (Z 6) 8 88 8 h6x88 h6x96)) (@span_join (Z 6) 16 104 24 (@span_join (Z 6) 8 104 8 h6x104 h6x112) (@span_join (Z 6) 8 120 16 h6x120 (@span_join (Z 6) 8 128 8 h6x128 h6x136))))) (@span_join (Z 6) 72 144 80 (@span_join (Z 6) 32 144 40 (@span_join (Z 6) 16 144 16 (@span_join (Z 6) 8 144 8 h6x144 h6x152) (@span_join (Z 6) 8 160 8 h6x160 h6x168)) (@span_join (Z 6) 16 176 24 (@span_join (Z 6) 8 176 8 h6x176 h6x184) (@span_join (Z 6) 8 192 16 h6x192 (@span_join (Z 6) 8 200 8 h6x200 h6x208)))) (@span_join (Z 6) 40 216 40 (@span_join (Z 6) 16 216 24 (@span_join (Z 6) 8 216 8 h6x216 h6x224) (@span_join (Z 6) 8 232 16 h6x232 (@span_join (Z 6) 8 240 8 h6x240 h6x248))) (@span_join (Z 6) 16 256 24 (@span_join (Z 6) 8 256 8 h6x256 h6x264) (@span_join (Z 6) 8 272 16 h6x272 (@span_join (Z 6) 8 280 8 h6x280 h6x288)))))) (@span_join (Z 6) 152 296 150 (@span_join (Z 6) 72 296 80 (@span_join (Z 6) 32 296 40 (@span_join (Z 6) 16 296 16 (@span_join (Z 6) 8 296 8 h6x296 h6x304) (@span_join (Z 6) 8 312 8 h6x312 h6x320)) (@span_join (Z 6) 16 328 24 (@span_join (Z 6) 8 328 8 h6x328 h6x336) (@span_join (Z 6) 8 344 16 h6x344 (@span_join (Z 6) 8 352 8 h6x352 h6x360)))) (@span_join (Z 6) 40 368 40 (@span_join (Z 6) 16 368 24 (@span_join (Z 6) 8 368 8 h6x368 h6x376) (@span_join (Z 6) 8 384 16 h6x384 (@span_join (Z 6) 8 392 8 h6x392 h6x400))) (@span_join (Z 6) 16 408 24 (@span_join (Z 6) 8 408 8 h6x408 h6x416) (@span_join (Z 6) 8 424 16 h6x424 (@span_join (Z 6) 8 432 8 h6x432 h6x440))))) (@span_join (Z 6) 72 448 78 (@span_join (Z 6) 32 448 40 (@span_join (Z 6) 16 448 16 (@span_join (Z 6) 8 448 8 h6x448 h6x456) (@span_join (Z 6) 8 464 8 h6x464 h6x472)) (@span_join (Z 6) 16 480 24 (@span_join (Z 6) 8 480 8 h6x480 h6x488) (@span_join (Z 6) 8 496 16 h6x496 (@span_join (Z 6) 8 504 8 h6x504 h6x512)))) (@span_join (Z 6) 40 520 38 (@span_join (Z 6) 16 520 24 (@span_join (Z 6) 8 520 8 h6x520 h6x528) (@span_join (Z 6) 8 536 16 h6x536 (@span_join (Z 6) 8 544 8 h6x544 h6x552))) (@span_join (Z 6) 16 560 22 (@span_join (Z 6) 8 560 8 h6x560 h6x568) (@span_join (Z 6) 8 576 14 h6x576 (@span_join (Z 6) 8 584 6 h6x584 h6x592)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h7x0 : span (Z 7) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h7x8 : span (Z 7) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h7x16 : span (Z 7) 8 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h7x24 : span (Z 7) 8 24 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h7x32 : span (Z 7) 8 32 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h7x40 : span (Z 7) 5 40 = true := by decide +kernel
theorem z7 : span (Z 7) 45 0 = true := (@span_join (Z 7) 24 0 21 (@span_join (Z 7) 8 0 16 h7x0 (@span_join (Z 7) 8 8 8 h7x8 h7x16)) (@span_join (Z 7) 8 24 13 h7x24 (@span_join (Z 7) 8 32 5 h7x32 h7x40)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h8x0 : span (Z 8) 1 0 = true := by decide +kernel
theorem z8 : span (Z 8) 1 0 = true := h8x0

theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · simp [NN]
  · simp [NN]
  · intro i hi
    exact span_ok z2 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z3 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z4 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z5 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z6 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z7 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z8 i (Nat.zero_le i) (by simpa [NN] using hi)

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : NatRun (mask 36) (goal 36) s xsG) : False := by
  have hl := run_len h
  have hlen : xsG.length = 6 := by decide +kernel
  rw [hlen] at hl
  have hlo : 5 ≤ s := by omega
  interval_cases s
  · exact bar_all (ori := id) (fun h => h) checked 5 (by decide) 116 (by decide)
      (Run.perm (by decide +kernel : xsG.Perm (S 5 116)) h)
  · exact bar_all (ori := id) (fun h => h) checked 6 (by decide) 80 (by decide)
      (Run.perm (by decide +kernel : xsG.Perm (S 6 80)) h)
  · exact bar_all (ori := id) (fun h => h) checked 7 (by decide) 9 (by decide)
      (Run.perm (by decide +kernel : xsG.Perm (S 7 9)) h)
  · exact bar_all (ori := id) (fun h => h) checked 8 (by decide) 0 (by decide)
      (Run.perm (by decide +kernel : xsG.Perm (S 8 0)) h)

theorem excludeTarget : ¬ HasCircuitSize 6 tgtFn 8 := mainG noRunFull

end Leaf5454


def witnessCirc : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.and, [8, 10]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.and, [12, 13]⟩], 14⟩

theorem upper : HasCircuitSize 6 (tblFn 6 16764905287603191808) 9 := by
  refine ⟨witnessCirc, by simp [FanInTwo, witnessCirc], by decide, ?_⟩
  have eq : (fun x : Fin 6 → Bool => witnessCirc.eval (List.ofFn x)) = tblFn 6 16764905287603191808 := eqN (by decide)
  exact congrFun eq

theorem lower : ∀ t : ℕ, HasCircuitSize 6 (tblFn 6 16764905287603191808) t → 9 ≤ t := by
  intro t h
  by_contra hlt
  obtain ⟨C, fan, sz, ev⟩ := h
  exact Leaf5454.excludeTarget ⟨C, fan, by omega, ev⟩

end PEqualNP.Outside.V_meta_77190__k9

open PEqualNP.Outside.V_meta_77190__k9 in
theorem PEqualNP.Outside.V_meta_77190__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764905287603191808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764905287603191808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨upper, lower⟩
