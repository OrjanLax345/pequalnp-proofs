import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1644_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped BigOperators

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_stepWire_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, stepWire, List.length_append, List.length_singleton]
    omega

lemma foldl_stepWire_getD_lt (gs : List Gate) (w : List Bool) {i : Nat} (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hi' : i < (stepWire w g).length := by
      rw [stepWire, List.length_append, List.length_singleton]; omega
    rw [ih (stepWire w g) hi']
    simp only [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma foldl_stepWire_getD_gate (gs : List Gate) (w : List Bool) {j : Nat} (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        ((gs.take j).foldl stepWire w).getD i false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero =>
      simp only [List.foldl_cons, Nat.add_zero, List.getElem_cons_zero, List.take_zero, List.foldl_nil]
      have hlen : w.length < (stepWire w g).length := by
        rw [stepWire, List.length_append, List.length_singleton]; omega
      rw [foldl_stepWire_getD_lt gs (stepWire w g) hlen]
      simp [stepWire]
    | succ k =>
      simp only [List.foldl_cons, List.getElem_cons_succ, List.take_succ_cons]
      have hk : k < gs.length := Nat.lt_of_succ_lt_succ hj
      have hlen : (stepWire w g).length = w.length + 1 := by
        rw [stepWire, List.length_append, List.length_singleton]
      have heq : w.length + (k + 1) = (stepWire w g).length + k := by omega
      rw [heq]
      exact ih (stepWire w g) hk

lemma circuit_eval_gate_or {N : Nat} (C : Circuit) (x : List Bool) (hx : x.length = N)
    (hrb : ReadsBack N C)
    (hor : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    {j : Nat} (hj : j < C.gates.length) :
    (C.wires x).getD (N + j) false =
      ((C.wires x).getD ((gateAt C j).inputs.getD 0 0) false ||
       (C.wires x).getD ((gateAt C j).inputs.getD 1 0) false) := by
  rw [wires_eq_foldl, ← hx, foldl_stepWire_getD_gate C.gates x hj]
  have hgmem : C.gates[j] ∈ C.gates := List.getElem_mem hj
  obtain ⟨hop, hlen⟩ := hor _ hgmem
  have hga : gateAt C j = C.gates[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hga]
  rcases hin : (C.gates[j]).inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp [hin] at hlen
  · simp [hin] at hlen
  · have ha_lt : a < N + j := by
      apply hrb j hj a
      rw [hga, hin]; simp
    have hb_lt : b < N + j := by
      apply hrb j hj b
      rw [hga, hin]; simp
    have htake_len : ((C.gates.take j).foldl stepWire x).length = N + j := by
      rw [foldl_stepWire_length, hx, List.length_take, Nat.min_eq_left (le_of_lt hj)]
    have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
    have hget : ∀ i < N + j, ((C.gates.take j).foldl stepWire x).getD i false =
        (C.gates.foldl stepWire x).getD i false := by
      intro i hi
      conv_rhs => rw [hsplit, List.foldl_append]
      exact (foldl_stepWire_getD_lt (C.gates.drop j) ((C.gates.take j).foldl stepWire x) (by omega)).symm
    rw [hop]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [hget a ha_lt, hget b hb_lt]
  · simp [hin] at hlen

def reachSet (N : Nat) (C : Circuit) : Nat → Finset Nat
  | 0 => if 0 < N then {0} else ∅
  | w + 1 =>
    if w + 1 < N then {w + 1}
    else
      let g := gateAt C (w + 1 - N)
      let a := g.inputs.getD 0 0
      let b := g.inputs.getD 1 0
      (if a < w + 1 then reachSet N C a else ∅) ∪
      (if b < w + 1 then reachSet N C b else ∅)
termination_by w => w
decreasing_by
  · assumption
  · assumption

lemma reachSet_lt {N : Nat} (C : Circuit) {w : Nat} (hw : w < N) :
    reachSet N C w = {w} := by
  cases w with
  | zero => unfold reachSet; simp [hw]
  | succ k => unfold reachSet; simp [hw]

lemma reachSet_gate {N : Nat} (C : Circuit) (hrb : ReadsBack N C)
    {j : Nat} (hj : j < C.gates.length)
    (hor : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    reachSet N C (N + j) =
      reachSet N C ((gateAt C j).inputs.getD 0 0) ∪
      reachSet N C ((gateAt C j).inputs.getD 1 0) := by
  have hga : gateAt C j = C.gates[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hlen : (gateAt C j).inputs.length = 2 := by
    rw [hga]; exact (hor _ (List.getElem_mem hj)).2
  have ha_mem : (gateAt C j).inputs.getD 0 0 ∈ (gateAt C j).inputs := by
    rcases h : (gateAt C j).inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [h] at hlen ⊢
  have hb_mem : (gateAt C j).inputs.getD 1 0 ∈ (gateAt C j).inputs := by
    rcases h : (gateAt C j).inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [h] at hlen ⊢
  have ha_lt : (gateAt C j).inputs.getD 0 0 < N + j := hrb j hj _ ha_mem
  have hb_lt : (gateAt C j).inputs.getD 1 0 < N + j := hrb j hj _ hb_mem
  have hpos : 0 < N + j := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hnotlt : ¬ (N + j < N) := by omega
  have hsub : N + j - N = j := Nat.add_sub_cancel_left N j
  have hm' : m + 1 = N + j := hm.symm
  conv_lhs => rw [hm]; unfold reachSet
  simp only [hm', hnotlt, ↓reduceIte, hsub, ha_lt, hb_lt]

lemma reachSet_subset_range {N : Nat} (C : Circuit) (w : Nat) :
    reachSet N C w ⊆ Finset.range N := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    cases w with
    | zero =>
      unfold reachSet
      by_cases h0 : 0 < N
      · simp [h0]
      · simp [h0]
    | succ k =>
      by_cases hk : k + 1 < N
      · rw [reachSet_lt C hk]
        intro r hr
        rw [Finset.mem_singleton] at hr
        subst hr
        exact Finset.mem_range.mpr hk
      · unfold reachSet
        simp only [hk, ↓reduceIte]
        refine Finset.union_subset ?_ ?_
        · split_ifs with ha
          · exact ih _ ha
          · exact Finset.empty_subset _
        · split_ifs with hb
          · exact ih _ hb
          · exact Finset.empty_subset _

lemma eval_iff_exists_reachSet {N : Nat} (C : Circuit) (x : List Bool) (hx : x.length = N)
    (hrb : ReadsBack N C)
    (hor : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    {w : Nat} (hw : w < N + C.size) :
    (C.wires x).getD w false = true ↔ ∃ r ∈ reachSet N C w, x.getD r false = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hlt : w < N
    · rw [reachSet_lt C hlt, wires_eq_foldl, foldl_stepWire_getD_lt C.gates x (by omega)]
      simp
    · have hj : w - N < C.gates.length := by
        change w < N + C.gates.length at hw; omega
      have hweq : w = N + (w - N) := by omega
      rw [hweq, circuit_eval_gate_or C x hx hrb hor hj, reachSet_gate C hrb hj hor]
      have hga : gateAt C (w - N) = C.gates[w - N] := by
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      have hlen : (gateAt C (w - N)).inputs.length = 2 := by
        rw [hga]; exact (hor _ (List.getElem_mem hj)).2
      have ha_mem : (gateAt C (w - N)).inputs.getD 0 0 ∈ (gateAt C (w - N)).inputs := by
        rcases h : (gateAt C (w - N)).inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [h] at hlen ⊢
      have hb_mem : (gateAt C (w - N)).inputs.getD 1 0 ∈ (gateAt C (w - N)).inputs := by
        rcases h : (gateAt C (w - N)).inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [h] at hlen ⊢
      have ha_lt : (gateAt C (w - N)).inputs.getD 0 0 < w := by
        have := hrb (w - N) hj _ ha_mem; omega
      have hb_lt : (gateAt C (w - N)).inputs.getD 1 0 < w := by
        have := hrb (w - N) hj _ hb_mem; omega
      rw [Bool.or_eq_true, ih _ ha_lt (by omega), ih _ hb_lt (by omega)]
      constructor
      · rintro (⟨r, hr, hxr⟩ | ⟨r, hr, hxr⟩)
        · exact ⟨r, Finset.mem_union_left _ hr, hxr⟩
        · exact ⟨r, Finset.mem_union_right _ hr, hxr⟩
      · rintro ⟨r, hr, hxr⟩
        rcases Finset.mem_union.mp hr with h1 | h2
        · exact Or.inl ⟨r, h1, hxr⟩
        · exact Or.inr ⟨r, h2, hxr⟩

lemma reachSet_union_card_le {N : Nat} (C : Circuit)
    (hrb : ReadsBack N C)
    (hor : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    {u v : Nat} (hu : u < N + C.size) (hv : v < N + C.size) :
    (reachSet N C u ∪ reachSet N C v).card ≤ C.size + 2 := by
  have hstep : ∀ k : Nat, k ≤ C.size →
      ∃ W : Finset Nat, (∀ w ∈ W, w < N + (C.size - k)) ∧
        reachSet N C u ∪ reachSet N C v ⊆ W.biUnion (reachSet N C) ∧
        W.card ≤ k + 2 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨{u, v}, ?_, ?_, ?_⟩
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> omega
      · intro r hr
        rcases Finset.mem_union.mp hr with h1 | h2
        · exact Finset.mem_biUnion.mpr ⟨u, by simp, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨v, by simp, h2⟩
      · exact Finset.card_le_two
    | succ k ih =>
      obtain ⟨W, hWlt, hWsub, hWcard⟩ := ih (by omega)
      set j := C.size - (k + 1) with hj_def
      have hj_lt : j < C.gates.length := by change C.size - (k + 1) < C.size; omega
      have hprev : C.size - k = j + 1 := by omega
      by_cases hmem : N + j ∈ W
      · let a := (gateAt C j).inputs.getD 0 0
        let b := (gateAt C j).inputs.getD 1 0
        let W' := (W.erase (N + j)) ∪ {a, b}
        have hga : gateAt C j = C.gates[j] := by
          simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
        have hlen : (gateAt C j).inputs.length = 2 := by
          rw [hga]; exact (hor _ (List.getElem_mem hj_lt)).2
        have ha_mem : a ∈ (gateAt C j).inputs := by
          change (gateAt C j).inputs.getD 0 0 ∈ _
          rcases h : (gateAt C j).inputs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [h] at hlen ⊢
        have hb_mem : b ∈ (gateAt C j).inputs := by
          change (gateAt C j).inputs.getD 1 0 ∈ _
          rcases h : (gateAt C j).inputs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [h] at hlen ⊢
        have ha_lt : a < N + j := hrb j hj_lt _ ha_mem
        have hb_lt : b < N + j := hrb j hj_lt _ hb_mem
        refine ⟨W', ?_, ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_union.mp hw with h1 | h2
          · have hne : w ≠ N + j := (Finset.mem_erase.mp h1).1
            have hlt := hWlt w (Finset.mem_erase.mp h1).2
            omega
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl <;> omega
        · intro r hr
          obtain ⟨w, hwW, hrw⟩ := Finset.mem_biUnion.mp (hWsub hr)
          by_cases hweq : w = N + j
          · subst hweq
            rw [reachSet_gate C hrb hj_lt hor] at hrw
            rcases Finset.mem_union.mp hrw with h1 | h2
            · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_right _ (by simp), h1⟩
            · exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_union_right _ (by simp), h2⟩
          · exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hweq, hwW⟩), hrw⟩
        · have h1 : W'.card ≤ (W.erase (N + j)).card + ({a, b} : Finset Nat).card := Finset.card_union_le _ _
          have h2 : (W.erase (N + j)).card = W.card - 1 := Finset.card_erase_of_mem hmem
          have h3 : ({a, b} : Finset Nat).card ≤ 2 := Finset.card_le_two
          have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨N + j, hmem⟩
          omega
      · refine ⟨W, ?_, hWsub, by omega⟩
        intro w hw
        have hlt := hWlt w hw
        have hne : w ≠ N + j := fun h => hmem (h ▸ hw)
        omega
  obtain ⟨W, hWlt, hWsub, hWcard⟩ := hstep C.size (le_refl _)
  have hbi : W.biUnion (reachSet N C) ⊆ W := by
    intro r hr
    obtain ⟨w, hwW, hrw⟩ := Finset.mem_biUnion.mp hr
    have hwlt : w < N := by have := hWlt w hwW; omega
    rw [reachSet_lt C hwlt, Finset.mem_singleton] at hrw
    subst hrw
    exact hwW
  exact le_trans (Finset.card_le_card (hWsub.trans hbi)) hWcard

def orChainAux (base acc : Nat) : List Nat → List Gate × Nat
  | [] => ([], acc)
  | w :: ws =>
    let res := orChainAux (base + 1) base ws
    (⟨GateOp.or, [acc, w]⟩ :: res.1, res.2)

lemma orChainAux_length (base acc : Nat) (ws : List Nat) :
    (orChainAux base acc ws).1.length = ws.length := by
  induction ws generalizing base acc with
  | nil => simp [orChainAux]
  | cons w ws ih => simp [orChainAux, ih]

lemma orChainAux_out_lt (base acc : Nat) (ws : List Nat) (hacc : acc < base) :
    (orChainAux base acc ws).2 < base + ws.length := by
  induction ws generalizing base acc with
  | nil => simpa [orChainAux] using hacc
  | cons w ws ih =>
    simp only [orChainAux, List.length_cons]
    have h1 := ih (base + 1) base (by omega)
    omega

lemma orChainAux_gates_ok (base acc : Nat) (ws : List Nat) :
    ∀ g ∈ (orChainAux base acc ws).1, g.op = GateOp.or ∧ g.inputs.length = 2 := by
  induction ws generalizing base acc with
  | nil => simp [orChainAux]
  | cons w ws ih =>
    intro g hg
    simp only [orChainAux, List.mem_cons] at hg
    rcases hg with rfl | hrest
    · simp
    · exact ih (base + 1) base g hrest

lemma orChainAux_readsBack (base acc : Nat) (ws : List Nat)
    (hacc : acc < base) (hws : ∀ w ∈ ws, w < base) :
    ∀ j < (orChainAux base acc ws).1.length,
      ∀ i ∈ ((orChainAux base acc ws).1.getD j ⟨GateOp.or, []⟩).inputs, i < base + j := by
  induction ws generalizing base acc with
  | nil => simp [orChainAux]
  | cons w ws ih =>
    intro j hj i hi
    cases j with
    | zero =>
      simp only [orChainAux, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · omega
      · have := hws i (by simp); omega
    | succ k =>
      simp only [orChainAux, List.length_cons, List.getD_cons_succ] at hj hi
      have hk : k < (orChainAux (base + 1) base ws).1.length := Nat.lt_of_succ_lt_succ hj
      have h1 := ih (base + 1) base (by omega) (fun u hu => by have := hws u (by simp [hu]); omega) k hk i hi
      omega

lemma orChainAux_eval (base acc : Nat) (ws : List Nat) (wires : List Bool)
    (hlen : wires.length = base) (hacc : acc < base) (hws : ∀ w ∈ ws, w < base) :
    ((orChainAux base acc ws).1.foldl stepWire wires).getD (orChainAux base acc ws).2 false = true ↔
      wires.getD acc false = true ∨ ∃ w ∈ ws, wires.getD w false = true := by
  induction ws generalizing base acc wires with
  | nil => simp [orChainAux]
  | cons w ws ih =>
    simp only [orChainAux, List.foldl_cons]
    let g0 : Gate := ⟨GateOp.or, [acc, w]⟩
    let wires1 := stepWire wires g0
    have hlen1 : wires1.length = base + 1 := by
      dsimp only [wires1]
      rw [stepWire, List.length_append, List.length_singleton, hlen]
    have hws1 : ∀ u ∈ ws, u < base + 1 := fun u hu => by
      have := hws u (by simp [hu]); omega
    rw [ih (base + 1) base wires1 hlen1 (by omega) hws1]
    have hbase_val : wires1.getD base false = (wires.getD acc false || wires.getD w false) := by
      simp [wires1, stepWire, g0, hlen, GateOp.eval]
    have hprev : ∀ u ∈ ws, wires1.getD u false = wires.getD u false := by
      intro u hu
      have hult : u < wires.length := by rw [hlen]; exact hws u (by simp [hu])
      simp only [wires1, stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hult]
    rw [hbase_val, Bool.or_eq_true]
    constructor
    · rintro ((h1 | h2) | ⟨u, hu, hvu⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨w, by simp, h2⟩
      · rw [hprev u hu] at hvu
        exact Or.inr ⟨u, by simp [hu], hvu⟩
    · rintro (h1 | ⟨u, hu, hvu⟩)
      · exact Or.inl (Or.inl h1)
      · simp only [List.mem_cons] at hu
        rcases hu with rfl | hrest
        · exact Or.inl (Or.inr hvu)
        · exact Or.inr ⟨u, hrest, by rw [hprev u hrest]; exact hvu⟩

def fitsOf {m n : Nat} (F : Finset (Finset (Fin m ⊕ Fin n)))
    (D : Finset (Fin m × Fin n)) (t : Fin m × Fin n → Bool) (s : Nat) : Prop :=
  let bank := fun (e : Fin m × Fin n) =>
    F.toList.map (fun B => decide (Sum.inl e.1 ∈ B ∨ Sum.inr e.2 ∈ B))
  ∃ (C : Circuit) (u v : Nat),
    ReadsBack F.card C ∧
    (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
    u < F.card + C.size ∧ v < F.card + C.size ∧ C.size + 1 ≤ s ∧
    ∀ e ∈ D, (({C with output := u} : Circuit).eval (bank e) &&
      ({C with output := v} : Circuit).eval (bank e)) = t e

lemma lower_dir {m n : Nat} (F : Finset (Finset (Fin m ⊕ Fin n)))
    (D : Finset (Fin m × Fin n)) (t : Fin m × Fin n → Bool)
    (hFcard : ∀ B ∈ F, B.Nonempty ∧ B.card ≤ 2)
    (_hPne : (D.filter (fun e => t e = true)).Nonempty)
    (hXzero : ∀ i ∈ (D.filter (fun e => t e = true)).image Prod.fst, ∃ j : Fin n, (i, j) ∈ D ∧ t (i, j) = false)
    (hYzero : ∀ j ∈ (D.filter (fun e => t e = true)).image Prod.snd, ∃ i : Fin m, (i, j) ∈ D ∧ t (i, j) = false)
    {s : Nat} (hfit : fitsOf F D t s) :
    let P := D.filter (fun e => t e = true)
    let X := P.image Prod.fst
    let Y := P.image Prod.snd
    let A := (X.image (Sum.inl : Fin m → Fin m ⊕ Fin n)) ∪
      (Y.image (Sum.inr : Fin n → Fin m ⊕ Fin n))
    ∃ (color : Fin m ⊕ Fin n → Bool) (M : Finset (Finset (Fin m ⊕ Fin n))),
      (∀ e ∈ D, e.1 ∈ X → e.2 ∈ Y →
        (color (Sum.inl e.1) ^^ color (Sum.inr e.2)) = t e) ∧
      M ⊆ F ∧ (∀ B ∈ M, B.card = 2 ∧ B ⊆ A ∧ ∀ a ∈ B, ∀ b ∈ B, color a = color b) ∧
      (∀ B ∈ M, ∀ B' ∈ M, B ≠ B' → Disjoint B B') ∧ A.card ≤ s + 1 + M.card := by
  classical
  dsimp only
  set P := D.filter (fun e => t e = true)
  set X := P.image Prod.fst
  set Y := P.image Prod.snd
  set A := (X.image (Sum.inl : Fin m → Fin m ⊕ Fin n)) ∪
    (Y.image (Sum.inr : Fin n → Fin m ⊕ Fin n))
  obtain ⟨C, u, v, hrb, hor, hu, hv, hsz, heval⟩ := hfit
  let N := F.card
  let bank := fun (e : Fin m × Fin n) =>
    F.toList.map (fun B => decide (Sum.inl e.1 ∈ B ∨ Sum.inr e.2 ∈ B))
  have hbank_len : ∀ e, (bank e).length = N := fun e => by
    simp [bank, N]
  have htoList_len : F.toList.length = N := Finset.length_toList F
  let getB : Nat → Finset (Fin m ⊕ Fin n) := fun r => F.toList.getD r ∅
  have hgetB_mem : ∀ r < N, getB r ∈ F := fun r hr => by
    have hlt : r < F.toList.length := by rw [htoList_len]; exact hr
    have h1 : getB r = F.toList[r] := by simp [getB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [h1]
    exact Finset.mem_toList.mp (List.getElem_mem hlt)
  have hbank_getD : ∀ e r, r < N →
      ((bank e).getD r false = true ↔ Sum.inl e.1 ∈ getB r ∨ Sum.inr e.2 ∈ getB r) := by
    intro e r hr
    have hlt : r < F.toList.length := by rw [htoList_len]; exact hr
    have h1 : getB r = F.toList[r] := by simp [getB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have h2 : (bank e).getD r false = decide (Sum.inl e.1 ∈ F.toList[r] ∨ Sum.inr e.2 ∈ F.toList[r]) := by
      simp [bank, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [h2, h1, decide_eq_true_eq]
  let Ru := reachSet N C u
  let Rv := reachSet N C v
  let Su := Ru.image getB
  let Sv := Rv.image getB
  have hSu_sub : Su ⊆ F := by
    intro B hB
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hB
    exact hgetB_mem r (Finset.mem_range.mp (reachSet_subset_range C u hr))
  have hSv_sub : Sv ⊆ F := by
    intro B hB
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hB
    exact hgetB_mem r (Finset.mem_range.mp (reachSet_subset_range C v hr))
  have hu_iff : ∀ e, ({C with output := u} : Circuit).eval (bank e) = true ↔
      ∃ B ∈ Su, Sum.inl e.1 ∈ B ∨ Sum.inr e.2 ∈ B := by
    intro e
    change (C.wires (bank e)).getD u false = true ↔ _
    rw [eval_iff_exists_reachSet C (bank e) (hbank_len e) hrb hor hu]
    constructor
    · rintro ⟨r, hr, hbr⟩
      have hrlt : r < N := Finset.mem_range.mp (reachSet_subset_range C u hr)
      exact ⟨getB r, Finset.mem_image.mpr ⟨r, hr, rfl⟩, (hbank_getD e r hrlt).mp hbr⟩
    · rintro ⟨B, hB, horB⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hB
      have hrlt : r < N := Finset.mem_range.mp (reachSet_subset_range C u hr)
      exact ⟨r, hr, (hbank_getD e r hrlt).mpr horB⟩
  have hv_iff : ∀ e, ({C with output := v} : Circuit).eval (bank e) = true ↔
      ∃ B ∈ Sv, Sum.inl e.1 ∈ B ∨ Sum.inr e.2 ∈ B := by
    intro e
    change (C.wires (bank e)).getD v false = true ↔ _
    rw [eval_iff_exists_reachSet C (bank e) (hbank_len e) hrb hor hv]
    constructor
    · rintro ⟨r, hr, hbr⟩
      have hrlt : r < N := Finset.mem_range.mp (reachSet_subset_range C v hr)
      exact ⟨getB r, Finset.mem_image.mpr ⟨r, hr, rfl⟩, (hbank_getD e r hrlt).mp hbr⟩
    · rintro ⟨B, hB, horB⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hB
      have hrlt : r < N := Finset.mem_range.mp (reachSet_subset_range C v hr)
      exact ⟨r, hr, (hbank_getD e r hrlt).mpr horB⟩
  let Unames := Su.biUnion id
  let Vnames := Sv.biUnion id
  have hdisj_A : ∀ a ∈ A, ¬ (a ∈ Unames ∧ a ∈ Vnames) := by
    intro a ha ⟨haU, haV⟩
    obtain ⟨Bu, hBu, haBu⟩ := Finset.mem_biUnion.mp haU
    obtain ⟨Bv, hBv, haBv⟩ := Finset.mem_biUnion.mp haV
    rcases Finset.mem_union.mp ha with hX | hY
    · obtain ⟨i, hiX, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨j, hjD, htf⟩ := hXzero i hiX
      have h1 : ({C with output := u} : Circuit).eval (bank (i, j)) = true :=
        (hu_iff (i, j)).mpr ⟨Bu, hBu, Or.inl haBu⟩
      have h2 : ({C with output := v} : Circuit).eval (bank (i, j)) = true :=
        (hv_iff (i, j)).mpr ⟨Bv, hBv, Or.inl haBv⟩
      have hev := heval (i, j) hjD
      rw [h1, h2, htf] at hev
      simp at hev
    · obtain ⟨j, hjY, rfl⟩ := Finset.mem_image.mp hY
      obtain ⟨i, hiD, htf⟩ := hYzero j hjY
      have h1 : ({C with output := u} : Circuit).eval (bank (i, j)) = true :=
        (hu_iff (i, j)).mpr ⟨Bu, hBu, Or.inr haBu⟩
      have h2 : ({C with output := v} : Circuit).eval (bank (i, j)) = true :=
        (hv_iff (i, j)).mpr ⟨Bv, hBv, Or.inr haBv⟩
      have hev := heval (i, j) hiD
      rw [h1, h2, htf] at hev
      simp at hev
  have hP_opp : ∀ e ∈ P,
      (Sum.inl e.1 ∈ Unames ∧ Sum.inr e.2 ∈ Vnames) ∨
      (Sum.inl e.1 ∈ Vnames ∧ Sum.inr e.2 ∈ Unames) := by
    intro e heP
    have heD : e ∈ D := (Finset.mem_filter.mp heP).1
    have het : t e = true := (Finset.mem_filter.mp heP).2
    have hev := heval e heD
    rw [het, Bool.and_eq_true] at hev
    obtain ⟨Bu, hBu, hBu_or⟩ := (hu_iff e).mp hev.1
    obtain ⟨Bv, hBv, hBv_or⟩ := (hv_iff e).mp hev.2
    have h1A : Sum.inl e.1 ∈ A :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_image.mpr ⟨e, heP, rfl⟩, rfl⟩)
    have h2A : Sum.inr e.2 ∈ A :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.2, Finset.mem_image.mpr ⟨e, heP, rfl⟩, rfl⟩)
    rcases hBu_or with h1u | h2u
    · rcases hBv_or with h1v | h2v
      · exact (hdisj_A _ h1A ⟨Finset.mem_biUnion.mpr ⟨Bu, hBu, h1u⟩,
          Finset.mem_biUnion.mpr ⟨Bv, hBv, h1v⟩⟩).elim
      · exact Or.inl ⟨Finset.mem_biUnion.mpr ⟨Bu, hBu, h1u⟩,
          Finset.mem_biUnion.mpr ⟨Bv, hBv, h2v⟩⟩
    · rcases hBv_or with h1v | h2v
      · exact Or.inr ⟨Finset.mem_biUnion.mpr ⟨Bv, hBv, h1v⟩,
          Finset.mem_biUnion.mpr ⟨Bu, hBu, h2u⟩⟩
      · exact (hdisj_A _ h2A ⟨Finset.mem_biUnion.mpr ⟨Bu, hBu, h2u⟩,
          Finset.mem_biUnion.mpr ⟨Bv, hBv, h2v⟩⟩).elim
  have hAcov : ∀ a ∈ A, a ∈ Unames ∨ a ∈ Vnames := by
    intro a ha
    rcases Finset.mem_union.mp ha with hX | hY
    · obtain ⟨i, hiX, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨e, heP, rfl⟩ := Finset.mem_image.mp hiX
      rcases hP_opp e heP with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · obtain ⟨j, hjY, rfl⟩ := Finset.mem_image.mp hY
      obtain ⟨e, heP, rfl⟩ := Finset.mem_image.mp hjY
      rcases hP_opp e heP with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
  let color : Fin m ⊕ Fin n → Bool := fun a => decide (a ∈ Vnames)
  have hcolor_false : ∀ a ∈ A, color a = false ↔ a ∈ Unames := by
    intro a ha
    simp only [color, decide_eq_false_iff_not]
    constructor
    · intro hnotV
      rcases hAcov a ha with hU | hV
      · exact hU
      · exact (hnotV hV).elim
    · intro hU hV
      exact hdisj_A a ha ⟨hU, hV⟩
  have hcolor_true : ∀ a ∈ A, color a = true ↔ a ∈ Vnames := by
    intro a _
    simp [color]
  have hxor : ∀ e ∈ D, e.1 ∈ X → e.2 ∈ Y →
      (color (Sum.inl e.1) ^^ color (Sum.inr e.2)) = t e := by
    intro e heD heX heY
    have h1A : Sum.inl e.1 ∈ A := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.1, heX, rfl⟩)
    have h2A : Sum.inr e.2 ∈ A := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.2, heY, rfl⟩)
    cases ht : t e with
    | true =>
      have heP : e ∈ P := Finset.mem_filter.mpr ⟨heD, ht⟩
      rcases hP_opp e heP with ⟨h1U, h2V⟩ | ⟨h1V, h2U⟩
      · rw [(hcolor_false _ h1A).mpr h1U, (hcolor_true _ h2A).mpr h2V]; rfl
      · rw [(hcolor_true _ h1A).mpr h1V, (hcolor_false _ h2A).mpr h2U]; rfl
    | false =>
      by_contra hne
      have hdiff : color (Sum.inl e.1) ≠ color (Sum.inr e.2) := by
        cases h1 : color (Sum.inl e.1) <;> cases h2 : color (Sum.inr e.2) <;> simp_all
      have hpair : (Sum.inl e.1 ∈ Unames ∧ Sum.inr e.2 ∈ Vnames) ∨
          (Sum.inl e.1 ∈ Vnames ∧ Sum.inr e.2 ∈ Unames) := by
        cases h1 : color (Sum.inl e.1)
        · have h2 : color (Sum.inr e.2) = true := by
            cases h2' : color (Sum.inr e.2) <;> simp_all
          exact Or.inl ⟨(hcolor_false _ h1A).mp h1, (hcolor_true _ h2A).mp h2⟩
        · have h2 : color (Sum.inr e.2) = false := by
            cases h2' : color (Sum.inr e.2) <;> simp_all
          exact Or.inr ⟨(hcolor_true _ h1A).mp h1, (hcolor_false _ h2A).mp h2⟩
      have hev := heval e heD
      rw [ht] at hev
      rcases hpair with ⟨h1U, h2V⟩ | ⟨h1V, h2U⟩
      · obtain ⟨Bu, hBu, haBu⟩ := Finset.mem_biUnion.mp h1U
        obtain ⟨Bv, hBv, haBv⟩ := Finset.mem_biUnion.mp h2V
        have h1 := (hu_iff e).mpr ⟨Bu, hBu, Or.inl haBu⟩
        have h2 := (hv_iff e).mpr ⟨Bv, hBv, Or.inr haBv⟩
        rw [h1, h2] at hev; simp at hev
      · obtain ⟨Bv, hBv, haBv⟩ := Finset.mem_biUnion.mp h1V
        obtain ⟨Bu, hBu, haBu⟩ := Finset.mem_biUnion.mp h2U
        have h1 := (hu_iff e).mpr ⟨Bu, hBu, Or.inr haBu⟩
        have h2 := (hv_iff e).mpr ⟨Bv, hBv, Or.inl haBv⟩
        rw [h1, h2] at hev; simp at hev
  have hex_B : ∀ a : Fin m ⊕ Fin n, a ∈ A → ∃ B ∈ Su ∪ Sv, a ∈ B := by
    intro a ha
    rcases hAcov a ha with hU | hV
    · obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp hU
      exact ⟨B, Finset.mem_union_left _ hB, haB⟩
    · obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp hV
      exact ⟨B, Finset.mem_union_right _ hB, haB⟩
  let pick : Fin m ⊕ Fin n → Finset (Fin m ⊕ Fin n) := fun a =>
    if ha : a ∈ A then Classical.choose (hex_B a ha) else ∅
  have hpick_mem : ∀ a ∈ A, pick a ∈ Su ∪ Sv ∧ a ∈ pick a := fun a ha => by
    simp only [pick, ha, ↓reduceDIte]
    exact Classical.choose_spec (hex_B a ha)
  let Q := A.image pick
  have hQsub : Q ⊆ Su ∪ Sv := by
    intro B hB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hB
    exact (hpick_mem a ha).1
  have hSuSv_card : (Su ∪ Sv).card ≤ C.size + 2 := by
    have heq : Su ∪ Sv = (Ru ∪ Rv).image getB := (Finset.image_union (f := getB) Ru Rv).symm
    rw [heq]
    exact le_trans Finset.card_image_le (reachSet_union_card_le C hrb hor hu hv)
  have hQcard : Q.card ≤ s + 1 := by
    have h1 : Q.card ≤ (Su ∪ Sv).card := Finset.card_le_card hQsub
    omega
  let fib : Finset (Fin m ⊕ Fin n) → Finset (Fin m ⊕ Fin n) := fun B =>
    A.filter (fun a => pick a = B)
  let M := Q.filter (fun B => (fib B).card = 2)
  have hfib_sub : ∀ B, fib B ⊆ B := by
    intro B a ha
    have hf := Finset.mem_filter.mp ha
    have := (hpick_mem a hf.1).2
    rwa [hf.2] at this
  have hMsub : M ⊆ F := by
    intro B hB
    have hBQ : B ∈ Q := (Finset.mem_filter.mp hB).1
    rcases Finset.mem_union.mp (hQsub hBQ) with h1 | h2
    · exact hSu_sub h1
    · exact hSv_sub h2
  have hMeq_fib : ∀ B ∈ M, B = fib B := by
    intro B hB
    have hcard2 : (fib B).card = 2 := (Finset.mem_filter.mp hB).2
    have hle2 : B.card ≤ 2 := (hFcard B (hMsub hB)).2
    exact (Finset.eq_of_subset_of_card_le (hfib_sub B) (by omega)).symm
  have hMprop : ∀ B ∈ M, B.card = 2 ∧ B ⊆ A ∧ ∀ a ∈ B, ∀ b ∈ B, color a = color b := by
    intro B hB
    have heq := hMeq_fib B hB
    have hcard2 : (fib B).card = 2 := (Finset.mem_filter.mp hB).2
    have hBA : B ⊆ A := by rw [heq]; exact Finset.filter_subset _ A
    refine ⟨by rw [heq]; exact hcard2, hBA, fun a ha b hb => ?_⟩
    have hBQ : B ∈ Q := (Finset.mem_filter.mp hB).1
    rcases Finset.mem_union.mp (hQsub hBQ) with hBSu | hBSv
    · have haU : a ∈ Unames := Finset.mem_biUnion.mpr ⟨B, hBSu, ha⟩
      have hbU : b ∈ Unames := Finset.mem_biUnion.mpr ⟨B, hBSu, hb⟩
      rw [(hcolor_false a (hBA ha)).mpr haU, (hcolor_false b (hBA hb)).mpr hbU]
    · have haV : a ∈ Vnames := Finset.mem_biUnion.mpr ⟨B, hBSv, ha⟩
      have hbV : b ∈ Vnames := Finset.mem_biUnion.mpr ⟨B, hBSv, hb⟩
      rw [(hcolor_true a (hBA ha)).mpr haV, (hcolor_true b (hBA hb)).mpr hbV]
  have hMdisj : ∀ B ∈ M, ∀ B' ∈ M, B ≠ B' → Disjoint B B' := by
    intro B hB B' hB' hne
    rw [hMeq_fib B hB, hMeq_fib B' hB', Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := (Finset.mem_filter.mp ha1).2
    have h2 := (Finset.mem_filter.mp ha2).2
    exact hne (h1.symm.trans h2)
  have hAcard : A.card ≤ s + 1 + M.card := by
    have hsum : A.card = ∑ B ∈ Q, (fib B).card := by
      have hpart : A = Q.biUnion fib := by
        ext a
        simp only [fib, Q, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro ha; exact ⟨pick a, ⟨a, ha, rfl⟩, ha, rfl⟩
        · rintro ⟨_, _, ha, _⟩; exact ha
      have hdisj : Set.PairwiseDisjoint (↑Q) fib := by
        intro B1 _ B2 _ hne
        exact Finset.disjoint_left.mpr (fun a h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      conv_lhs => rw [hpart, Finset.card_biUnion hdisj]
    have hfib_le : ∀ B ∈ Q, (fib B).card ≤ 1 + (if B ∈ M then 1 else 0) := by
      intro B hBQ
      have hBF : B ∈ F := by
        rcases Finset.mem_union.mp (hQsub hBQ) with h1 | h2
        · exact hSu_sub h1
        · exact hSv_sub h2
      have hle2 : (fib B).card ≤ 2 := le_trans (Finset.card_le_card (hfib_sub B)) (hFcard B hBF).2
      by_cases hBM : B ∈ M
      · simp only [hBM, ↓reduceIte]; omega
      · simp only [hBM, ↓reduceIte]
        have hne2 : (fib B).card ≠ 2 := fun h => hBM (Finset.mem_filter.mpr ⟨hBQ, h⟩)
        omega
    have hsum_le : ∑ B ∈ Q, (fib B).card ≤ ∑ B ∈ Q, (1 + if B ∈ M then 1 else 0) :=
      Finset.sum_le_sum hfib_le
    have hrhs : ∑ B ∈ Q, (1 + if B ∈ M then 1 else 0) = Q.card + M.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ Q),
        Nat.cast_id]
    omega
  exact ⟨color, M, hxor, hMsub, hMprop, hMdisj, hAcard⟩

lemma upper_dir {m n : Nat} (F : Finset (Finset (Fin m ⊕ Fin n)))
    (D : Finset (Fin m × Fin n)) (t : Fin m × Fin n → Bool)
    (hsingle : ∀ a : Fin m ⊕ Fin n, {a} ∈ F)
    (hPne : (D.filter (fun e => t e = true)).Nonempty)
    {s : Nat}
    (hcol :
      let P := D.filter (fun e => t e = true)
      let X := P.image Prod.fst
      let Y := P.image Prod.snd
      let A := (X.image (Sum.inl : Fin m → Fin m ⊕ Fin n)) ∪
        (Y.image (Sum.inr : Fin n → Fin m ⊕ Fin n))
      ∃ (color : Fin m ⊕ Fin n → Bool) (M : Finset (Finset (Fin m ⊕ Fin n))),
        (∀ e ∈ D, e.1 ∈ X → e.2 ∈ Y →
          (color (Sum.inl e.1) ^^ color (Sum.inr e.2)) = t e) ∧
        M ⊆ F ∧ (∀ B ∈ M, B.card = 2 ∧ B ⊆ A ∧ ∀ a ∈ B, ∀ b ∈ B, color a = color b) ∧
        (∀ B ∈ M, ∀ B' ∈ M, B ≠ B' → Disjoint B B') ∧ A.card ≤ s + 1 + M.card) :
    fitsOf F D t s := by
  classical
  dsimp only at hcol
  set P := D.filter (fun e => t e = true)
  set X := P.image Prod.fst
  set Y := P.image Prod.snd
  set A := (X.image (Sum.inl : Fin m → Fin m ⊕ Fin n)) ∪
    (Y.image (Sum.inr : Fin n → Fin m ⊕ Fin n))
  obtain ⟨color, M, hxor, hMsub, hMprop, hMdisj, hAcard⟩ := hcol
  let Af := A.filter (fun a => color a = false)
  let At := A.filter (fun a => color a = true)
  let Mf := M.filter (fun B => ∀ a ∈ B, color a = false)
  let Mt := M.filter (fun B => ∀ a ∈ B, color a = true)
  have hM_part : M = Mf ∪ Mt := by
    ext B
    simp only [Mf, Mt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hBM
      obtain ⟨hcard2, _, hmono⟩ := hMprop B hBM
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      cases hc : color a0
      · left; exact ⟨hBM, fun a ha => (hmono a ha a0 ha0).trans hc⟩
      · right; exact ⟨hBM, fun a ha => (hmono a ha a0 ha0).trans hc⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hM_disj_fm : Disjoint Mf Mt := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    have hBM := (Finset.mem_filter.mp h1).1
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by have := (hMprop B hBM).1; omega : 0 < B.card)
    have hf := (Finset.mem_filter.mp h1).2 a0 ha0
    have ht := (Finset.mem_filter.mp h2).2 a0 ha0
    rw [hf] at ht; simp at ht
  have hA_part : A = Af ∪ At := by
    ext a
    simp only [Af, At, Finset.mem_union, Finset.mem_filter]
    cases color a <;> simp
  have hA_disj_ft : Disjoint Af At := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have hf := (Finset.mem_filter.mp h1).2
    have ht := (Finset.mem_filter.mp h2).2
    rw [hf] at ht; simp at ht
  have hAf_ne : Af.Nonempty := by
    obtain ⟨e, heP⟩ := hPne
    have heD := (Finset.mem_filter.mp heP).1
    have het := (Finset.mem_filter.mp heP).2
    have h1X : e.1 ∈ X := Finset.mem_image.mpr ⟨e, heP, rfl⟩
    have h2Y : e.2 ∈ Y := Finset.mem_image.mpr ⟨e, heP, rfl⟩
    have h1A : Sum.inl e.1 ∈ A := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.1, h1X, rfl⟩)
    have h2A : Sum.inr e.2 ∈ A := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.2, h2Y, rfl⟩)
    have hx := hxor e heD h1X h2Y
    rw [het] at hx
    cases hc1 : color (Sum.inl e.1)
    · exact ⟨Sum.inl e.1, Finset.mem_filter.mpr ⟨h1A, hc1⟩⟩
    · rw [hc1] at hx
      have hc2 : color (Sum.inr e.2) = false := by
        cases hc2' : color (Sum.inr e.2) <;> simp_all
      exact ⟨Sum.inr e.2, Finset.mem_filter.mpr ⟨h2A, hc2⟩⟩
  have hAt_ne : At.Nonempty := by
    obtain ⟨e, heP⟩ := hPne
    have heD := (Finset.mem_filter.mp heP).1
    have het := (Finset.mem_filter.mp heP).2
    have h1X : e.1 ∈ X := Finset.mem_image.mpr ⟨e, heP, rfl⟩
    have h2Y : e.2 ∈ Y := Finset.mem_image.mpr ⟨e, heP, rfl⟩
    have h1A : Sum.inl e.1 ∈ A := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.1, h1X, rfl⟩)
    have h2A : Sum.inr e.2 ∈ A := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.2, h2Y, rfl⟩)
    have hx := hxor e heD h1X h2Y
    rw [het] at hx
    cases hc1 : color (Sum.inl e.1)
    · rw [hc1] at hx
      have hc2 : color (Sum.inr e.2) = true := by
        cases hc2' : color (Sum.inr e.2) <;> simp_all
      exact ⟨Sum.inr e.2, Finset.mem_filter.mpr ⟨h2A, hc2⟩⟩
    · exact ⟨Sum.inl e.1, Finset.mem_filter.mpr ⟨h1A, hc1⟩⟩
  let Sf := Mf ∪ (Af \ Mf.biUnion id).image (fun a => ({a} : Finset (Fin m ⊕ Fin n)))
  let St := Mt ∪ (At \ Mt.biUnion id).image (fun a => ({a} : Finset (Fin m ⊕ Fin n)))
  have hSf_sub : Sf ⊆ F := by
    refine Finset.union_subset ((Finset.filter_subset _ M).trans hMsub) ?_
    intro B hB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hB
    exact hsingle a
  have hSt_sub : St ⊆ F := by
    refine Finset.union_subset ((Finset.filter_subset _ M).trans hMsub) ?_
    intro B hB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hB
    exact hsingle a
  have hMf_bi_sub : Mf.biUnion id ⊆ Af := by
    intro a ha
    obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha
    have hBM := (Finset.mem_filter.mp hB).1
    exact Finset.mem_filter.mpr ⟨(hMprop B hBM).2.1 haB, (Finset.mem_filter.mp hB).2 a haB⟩
  have hMt_bi_sub : Mt.biUnion id ⊆ At := by
    intro a ha
    obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha
    have hBM := (Finset.mem_filter.mp hB).1
    exact Finset.mem_filter.mpr ⟨(hMprop B hBM).2.1 haB, (Finset.mem_filter.mp hB).2 a haB⟩
  have hMf_bi_card : (Mf.biUnion id).card = 2 * Mf.card := by
    have hdisj : Set.PairwiseDisjoint (↑Mf) (id : Finset (Fin m ⊕ Fin n) → Finset (Fin m ⊕ Fin n)) := by
      intro B1 h1 B2 h2 hne
      exact hMdisj B1 (Finset.mem_filter.mp h1).1 B2 (Finset.mem_filter.mp h2).1 hne
    rw [Finset.card_biUnion hdisj]
    calc
      ∑ B ∈ Mf, B.card = ∑ _B ∈ Mf, 2 :=
        Finset.sum_congr rfl (fun B hB => (hMprop B (Finset.mem_filter.mp hB).1).1)
      _ = Mf.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * Mf.card := Nat.mul_comm _ _
  have hMt_bi_card : (Mt.biUnion id).card = 2 * Mt.card := by
    have hdisj : Set.PairwiseDisjoint (↑Mt) (id : Finset (Fin m ⊕ Fin n) → Finset (Fin m ⊕ Fin n)) := by
      intro B1 h1 B2 h2 hne
      exact hMdisj B1 (Finset.mem_filter.mp h1).1 B2 (Finset.mem_filter.mp h2).1 hne
    rw [Finset.card_biUnion hdisj]
    calc
      ∑ B ∈ Mt, B.card = ∑ _B ∈ Mt, 2 :=
        Finset.sum_congr rfl (fun B hB => (hMprop B (Finset.mem_filter.mp hB).1).1)
      _ = Mt.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * Mt.card := Nat.mul_comm _ _
  have hSf_disj : Disjoint Mf ((Af \ Mf.biUnion id).image (fun a => ({a} : Finset (Fin m ⊕ Fin n)))) := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h2
    have hcard2 := (hMprop {a} (Finset.mem_filter.mp h1).1).1
    simp at hcard2
  have hSt_disj : Disjoint Mt ((At \ Mt.biUnion id).image (fun a => ({a} : Finset (Fin m ⊕ Fin n)))) := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h2
    have hcard2 := (hMprop {a} (Finset.mem_filter.mp h1).1).1
    simp at hcard2
  have hSf_card : Sf.card = Af.card - Mf.card := by
    rw [Finset.card_union_of_disjoint hSf_disj,
      Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hMf_bi_sub, hMf_bi_card]
    have hle : 2 * Mf.card ≤ Af.card := by rw [← hMf_bi_card]; exact Finset.card_le_card hMf_bi_sub
    omega
  have hSt_card : St.card = At.card - Mt.card := by
    rw [Finset.card_union_of_disjoint hSt_disj,
      Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hMt_bi_sub, hMt_bi_card]
    have hle : 2 * Mt.card ≤ At.card := by rw [← hMt_bi_card]; exact Finset.card_le_card hMt_bi_sub
    omega
  have hSf_bi : Sf.biUnion id = Af := by
    ext a
    simp only [Sf, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, id_eq]
    constructor
    · rintro ⟨B, hB | ⟨x, ⟨hxAf, _⟩, rfl⟩, haB⟩
      · exact hMf_bi_sub (Finset.mem_biUnion.mpr ⟨B, hB, haB⟩)
      · rw [Finset.mem_singleton] at haB; subst haB; exact hxAf
    · intro haAf
      by_cases h1 : a ∈ Mf.biUnion id
      · obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp h1
        exact ⟨B, Or.inl hB, haB⟩
      · exact ⟨{a}, Or.inr ⟨a, ⟨haAf, fun ⟨B, hB, haB⟩ => h1 (Finset.mem_biUnion.mpr ⟨B, hB, haB⟩)⟩, rfl⟩,
          Finset.mem_singleton_self a⟩
  have hSt_bi : St.biUnion id = At := by
    ext a
    simp only [St, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, id_eq]
    constructor
    · rintro ⟨B, hB | ⟨x, ⟨hxAt, _⟩, rfl⟩, haB⟩
      · exact hMt_bi_sub (Finset.mem_biUnion.mpr ⟨B, hB, haB⟩)
      · rw [Finset.mem_singleton] at haB; subst haB; exact hxAt
    · intro haAt
      by_cases h1 : a ∈ Mt.biUnion id
      · obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp h1
        exact ⟨B, Or.inl hB, haB⟩
      · exact ⟨{a}, Or.inr ⟨a, ⟨haAt, fun ⟨B, hB, haB⟩ => h1 (Finset.mem_biUnion.mpr ⟨B, hB, haB⟩)⟩, rfl⟩,
          Finset.mem_singleton_self a⟩
  have hSf_ne : Sf.Nonempty := by
    obtain ⟨a, ha⟩ := hAf_ne
    rw [← hSf_bi] at ha
    obtain ⟨B, hB, _⟩ := Finset.mem_biUnion.mp ha
    exact ⟨B, hB⟩
  have hSt_ne : St.Nonempty := by
    obtain ⟨a, ha⟩ := hAt_ne
    rw [← hSt_bi] at ha
    obtain ⟨B, hB, _⟩ := Finset.mem_biUnion.mp ha
    exact ⟨B, hB⟩
  let idxOf : Finset (Fin m ⊕ Fin n) → Nat := fun B => F.toList.idxOf B
  have hidx_lt : ∀ B ∈ F, idxOf B < F.card := fun B hB => by
    rw [← Finset.length_toList F]
    exact List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hB)
  have hidx_get : ∀ B ∈ F, F.toList.getD (idxOf B) ∅ = B := fun B hB => by
    have hlt : idxOf B < F.toList.length := List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hB)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_idxOf hlt
  let lf := Sf.toList.map idxOf
  let lt := St.toList.map idxOf
  have hlf_ne : lf ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [lf, List.length_map, Finset.length_toList, List.length_nil] at hlen
    have := Finset.card_pos.mpr hSf_ne
    omega
  have hlt_ne : lt ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [lt, List.length_map, Finset.length_toList, List.length_nil] at hlen
    have := Finset.card_pos.mpr hSt_ne
    omega
  cases hlf_eq : lf with
  | nil => exact (hlf_ne hlf_eq).elim
  | cons f0 fs =>
    cases hlt_eq : lt with
    | nil => exact (hlt_ne hlt_eq).elim
    | cons t0 ts =>
      have hf_lt : ∀ w ∈ f0 :: fs, w < F.card := by
        intro w hw
        rw [← hlf_eq] at hw
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hw
        exact hidx_lt B (hSf_sub (Finset.mem_toList.mp hB))
      have ht_lt : ∀ w ∈ t0 :: ts, w < F.card := by
        intro w hw
        rw [← hlt_eq] at hw
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hw
        exact hidx_lt B (hSt_sub (Finset.mem_toList.mp hB))
      let res1 := orChainAux F.card f0 fs
      let base2 := F.card + res1.1.length
      let res2 := orChainAux base2 t0 ts
      let C : Circuit := ⟨res1.1 ++ res2.1, res1.2⟩
      have hCsize : C.size = fs.length + ts.length := by
        simp [C, Circuit.size, res1, res2, orChainAux_length]
      have hfs_len : fs.length = Sf.card - 1 := by
        have h1 : (f0 :: fs).length = Sf.card := by rw [← hlf_eq]; simp [lf]
        simp only [List.length_cons] at h1; omega
      have hts_len : ts.length = St.card - 1 := by
        have h1 : (t0 :: ts).length = St.card := by rw [← hlt_eq]; simp [lt]
        simp only [List.length_cons] at h1; omega
      have hA_sum : A.card = Af.card + At.card := by
        rw [hA_part, Finset.card_union_of_disjoint hA_disj_ft]
      have hM_sum : M.card = Mf.card + Mt.card := by
        rw [hM_part, Finset.card_union_of_disjoint hM_disj_fm]
      have hAf_ge : 2 * Mf.card ≤ Af.card := by
        rw [← hMf_bi_card]; exact Finset.card_le_card hMf_bi_sub
      have hAt_ge : 2 * Mt.card ≤ At.card := by
        rw [← hMt_bi_card]; exact Finset.card_le_card hMt_bi_sub
      have hSf_pos : 1 ≤ Sf.card := Finset.card_pos.mpr hSf_ne
      have hSt_pos : 1 ≤ St.card := Finset.card_pos.mpr hSt_ne
      refine ⟨C, res1.2, res2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj i hi
        simp only [C, List.length_append] at hj
        by_cases hj1 : j < res1.1.length
        · have hga : gateAt C j = res1.1.getD j ⟨GateOp.or, []⟩ := by
            simp only [gateAt, C, List.getD_eq_getElem?_getD, List.getElem?_append_left hj1]
          rw [hga] at hi
          exact orChainAux_readsBack F.card f0 fs (hf_lt f0 (by simp))
            (fun w hw => hf_lt w (by simp [hw])) j hj1 i hi
        · have hj2 : j - res1.1.length < res2.1.length := by omega
          have hga : gateAt C j = res2.1.getD (j - res1.1.length) ⟨GateOp.or, []⟩ := by
            simp only [gateAt, C, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : res1.1.length ≤ j)]
          rw [hga] at hi
          have h1 := orChainAux_readsBack base2 t0 ts (by have := ht_lt t0 (by simp); omega)
            (fun w hw => by have := ht_lt w (by simp [hw]); omega) (j - res1.1.length) hj2 i hi
          omega
      · intro g hg
        simp only [C, List.mem_append] at hg
        rcases hg with h1 | h2
        · exact orChainAux_gates_ok F.card f0 fs g h1
        · exact orChainAux_gates_ok base2 t0 ts g h2
      · have h1 : res1.2 < F.card + fs.length := orChainAux_out_lt F.card f0 fs (hf_lt f0 (by simp))
        have hlen1 : res1.1.length = fs.length := orChainAux_length F.card f0 fs
        omega
      · have h1 : res2.2 < base2 + ts.length := orChainAux_out_lt base2 t0 ts (by have := ht_lt t0 (by simp); omega)
        have hlen1 : res1.1.length = fs.length := orChainAux_length F.card f0 fs
        have hlen2 : res2.1.length = ts.length := orChainAux_length base2 t0 ts
        have hb2 : base2 = F.card + res1.1.length := rfl
        omega
      · omega
      · intro e heD
        let banke := F.toList.map (fun B => decide (Sum.inl e.1 ∈ B ∨ Sum.inr e.2 ∈ B))
        have hblen : banke.length = F.card := by simp [banke]
        have hbank_idx : ∀ B ∈ F, banke.getD (idxOf B) false = true ↔ Sum.inl e.1 ∈ B ∨ Sum.inr e.2 ∈ B := by
          intro B hBF
          have hlt : idxOf B < F.toList.length := List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hBF)
          have hg : F.toList[idxOf B] = B := List.getElem_idxOf hlt
          simp only [banke, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, decide_eq_true_eq]
          rw [hg]
        have hu_val : ({C with output := res1.2} : Circuit).eval banke = true ↔
            Sum.inl e.1 ∈ Af ∨ Sum.inr e.2 ∈ Af := by
          change ((res1.1 ++ res2.1).foldl stepWire banke).getD res1.2 false = true ↔ _
          rw [List.foldl_append]
          have hout1 : res1.2 < (res1.1.foldl stepWire banke).length := by
            rw [foldl_stepWire_length, hblen, orChainAux_length]
            exact orChainAux_out_lt F.card f0 fs (hf_lt f0 (by simp))
          rw [foldl_stepWire_getD_lt res2.1 _ hout1,
            orChainAux_eval F.card f0 fs banke hblen (hf_lt f0 (by simp)) (fun w hw => hf_lt w (by simp [hw]))]
          have hmem_iff : (banke.getD f0 false = true ∨ ∃ w ∈ fs, banke.getD w false = true) ↔
              ∃ w ∈ lf, banke.getD w false = true := by
            rw [hlf_eq]; simp
          rw [hmem_iff]
          constructor
          · rintro ⟨w, hw, hbw⟩
            obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hw
            have hBSf : B ∈ Sf := Finset.mem_toList.mp hB
            rcases (hbank_idx B (hSf_sub hBSf)).mp hbw with h1 | h2
            · left; rw [← hSf_bi]; exact Finset.mem_biUnion.mpr ⟨B, hBSf, h1⟩
            · right; rw [← hSf_bi]; exact Finset.mem_biUnion.mpr ⟨B, hBSf, h2⟩
          · rintro (h1 | h2)
            · rw [← hSf_bi] at h1
              obtain ⟨B, hBSf, haB⟩ := Finset.mem_biUnion.mp h1
              exact ⟨idxOf B, List.mem_map.mpr ⟨B, Finset.mem_toList.mpr hBSf, rfl⟩,
                (hbank_idx B (hSf_sub hBSf)).mpr (Or.inl haB)⟩
            · rw [← hSf_bi] at h2
              obtain ⟨B, hBSf, haB⟩ := Finset.mem_biUnion.mp h2
              exact ⟨idxOf B, List.mem_map.mpr ⟨B, Finset.mem_toList.mpr hBSf, rfl⟩,
                (hbank_idx B (hSf_sub hBSf)).mpr (Or.inr haB)⟩
        have hv_val : ({C with output := res2.2} : Circuit).eval banke = true ↔
            Sum.inl e.1 ∈ At ∨ Sum.inr e.2 ∈ At := by
          change ((res1.1 ++ res2.1).foldl stepWire banke).getD res2.2 false = true ↔ _
          rw [List.foldl_append]
          let w1 := res1.1.foldl stepWire banke
          have hw1len : w1.length = base2 := by
            rw [foldl_stepWire_length, hblen]
          rw [orChainAux_eval base2 t0 ts w1 hw1len (by have := ht_lt t0 (by simp); omega)
            (fun w hw => by have := ht_lt w (by simp [hw]); omega)]
          have hw1_get : ∀ w < F.card, w1.getD w false = banke.getD w false := fun w hw =>
            foldl_stepWire_getD_lt res1.1 banke (by rw [hblen]; exact hw)
          have hmem_iff : (w1.getD t0 false = true ∨ ∃ w ∈ ts, w1.getD w false = true) ↔
              ∃ w ∈ lt, banke.getD w false = true := by
            rw [hlt_eq]
            simp only [List.mem_cons, exists_eq_or_imp]
            rw [hw1_get t0 (ht_lt t0 (by simp))]
            constructor
            · rintro (h | ⟨w, hw, hbw⟩)
              · exact Or.inl h
              · exact Or.inr ⟨w, hw, by rwa [← hw1_get w (ht_lt w (by simp [hw]))]⟩
            · rintro (h | ⟨w, hw, hbw⟩)
              · exact Or.inl h
              · exact Or.inr ⟨w, hw, by rwa [hw1_get w (ht_lt w (by simp [hw]))]⟩
          rw [hmem_iff]
          constructor
          · rintro ⟨w, hw, hbw⟩
            obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hw
            have hBSt : B ∈ St := Finset.mem_toList.mp hB
            rcases (hbank_idx B (hSt_sub hBSt)).mp hbw with h1 | h2
            · left; rw [← hSt_bi]; exact Finset.mem_biUnion.mpr ⟨B, hBSt, h1⟩
            · right; rw [← hSt_bi]; exact Finset.mem_biUnion.mpr ⟨B, hBSt, h2⟩
          · rintro (h1 | h2)
            · rw [← hSt_bi] at h1
              obtain ⟨B, hBSt, haB⟩ := Finset.mem_biUnion.mp h1
              exact ⟨idxOf B, List.mem_map.mpr ⟨B, Finset.mem_toList.mpr hBSt, rfl⟩,
                (hbank_idx B (hSt_sub hBSt)).mpr (Or.inl haB)⟩
            · rw [← hSt_bi] at h2
              obtain ⟨B, hBSt, haB⟩ := Finset.mem_biUnion.mp h2
              exact ⟨idxOf B, List.mem_map.mpr ⟨B, Finset.mem_toList.mpr hBSt, rfl⟩,
                (hbank_idx B (hSt_sub hBSt)).mpr (Or.inr haB)⟩
        cases ht : t e with
        | true =>
          have heP : e ∈ P := Finset.mem_filter.mpr ⟨heD, ht⟩
          have h1X : e.1 ∈ X := Finset.mem_image.mpr ⟨e, heP, rfl⟩
          have h2Y : e.2 ∈ Y := Finset.mem_image.mpr ⟨e, heP, rfl⟩
          have h1A : Sum.inl e.1 ∈ A := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.1, h1X, rfl⟩)
          have h2A : Sum.inr e.2 ∈ A := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.2, h2Y, rfl⟩)
          have hx := hxor e heD h1X h2Y
          rw [ht] at hx
          rw [Bool.and_eq_true, hu_val, hv_val]
          cases hc1 : color (Sum.inl e.1)
          · rw [hc1] at hx
            have hc2 : color (Sum.inr e.2) = true := by cases hc2' : color (Sum.inr e.2) <;> simp_all
            exact ⟨Or.inl (Finset.mem_filter.mpr ⟨h1A, hc1⟩), Or.inr (Finset.mem_filter.mpr ⟨h2A, hc2⟩)⟩
          · rw [hc1] at hx
            have hc2 : color (Sum.inr e.2) = false := by cases hc2' : color (Sum.inr e.2) <;> simp_all
            exact ⟨Or.inr (Finset.mem_filter.mpr ⟨h2A, hc2⟩), Or.inl (Finset.mem_filter.mpr ⟨h1A, hc1⟩)⟩
        | false =>
          rw [Bool.and_eq_false_iff]
          by_contra hboth
          push Not at hboth
          have h1 := hu_val.mp (Bool.eq_true_of_not_eq_false hboth.1)
          have h2 := hv_val.mp (Bool.eq_true_of_not_eq_false hboth.2)
          rcases h1 with h1a | h1b
          · rcases h2 with h2a | h2b
            · exact Finset.disjoint_left.mp hA_disj_ft h1a h2a
            · have h1X : e.1 ∈ X := by
                have hA1 := (Finset.mem_filter.mp h1a).1
                rcases Finset.mem_union.mp hA1 with hX1 | hY1
                · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hX1
                  cases heq; exact hi
                · obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hY1
                  cases heq
              have h2Y : e.2 ∈ Y := by
                have hA2 := (Finset.mem_filter.mp h2b).1
                rcases Finset.mem_union.mp hA2 with hX2 | hY2
                · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hX2
                  cases heq
                · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hY2
                  cases heq; exact hj
              have hx := hxor e heD h1X h2Y
              rw [(Finset.mem_filter.mp h1a).2, (Finset.mem_filter.mp h2b).2, ht] at hx
              simp at hx
          · rcases h2 with h2a | h2b
            · have h1X : e.1 ∈ X := by
                have hA1 := (Finset.mem_filter.mp h2a).1
                rcases Finset.mem_union.mp hA1 with hX1 | hY1
                · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hX1
                  cases heq; exact hi
                · obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hY1
                  cases heq
              have h2Y : e.2 ∈ Y := by
                have hA2 := (Finset.mem_filter.mp h1b).1
                rcases Finset.mem_union.mp hA2 with hX2 | hY2
                · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hX2
                  cases heq
                · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hY2
                  cases heq; exact hj
              have hx := hxor e heD h1X h2Y
              rw [(Finset.mem_filter.mp h2a).2, (Finset.mem_filter.mp h1b).2, ht] at hx
              simp at hx
            · exact Finset.disjoint_left.mp hA_disj_ft h1b h2b

end PEqualNP.Outside.L_lib_1644_aux

theorem PEqualNP.Outside.L_lib_1644 :
let fits := fun {m n : Nat} (F : Finset (Finset (Fin m ⊕ Fin n)))
    (D : Finset (Fin m × Fin n)) (t : Fin m × Fin n → Bool) (s : Nat) =>
  let bank := fun (e : Fin m × Fin n) =>
    F.toList.map (fun B => decide (Sum.inl e.1 ∈ B ∨ Sum.inr e.2 ∈ B))
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack F.card C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    u < F.card+C.size ∧ v < F.card+C.size ∧ C.size+1 ≤ s ∧
    ∀ e ∈ D, ((({C with output := u} : PEqualNP.CircuitLowerBounds.Circuit).eval (bank e)) &&
      (({C with output := v} : PEqualNP.CircuitLowerBounds.Circuit).eval (bank e))) = t e
∀ (m n : Nat) (F : Finset (Finset (Fin m ⊕ Fin n)))
    (D : Finset (Fin m × Fin n)) (t : Fin m × Fin n → Bool),
  (∀ a : Fin m ⊕ Fin n, {a} ∈ F) → (∀ B ∈ F, B.Nonempty ∧ B.card ≤ 2) →
  let P := D.filter (fun e => t e = true)
  let X := P.image Prod.fst
  let Y := P.image Prod.snd
  let A := (X.image (Sum.inl : Fin m → Fin m ⊕ Fin n)) ∪
    (Y.image (Sum.inr : Fin n → Fin m ⊕ Fin n))
  P.Nonempty →
  (∀ i ∈ X, ∃ j : Fin n, (i,j) ∈ D ∧ t (i,j) = false) →
  (∀ j ∈ Y, ∃ i : Fin m, (i,j) ∈ D ∧ t (i,j) = false) →
  ∀ s : Nat, fits F D t s ↔
    ∃ (color : Fin m ⊕ Fin n → Bool) (M : Finset (Finset (Fin m ⊕ Fin n))),
      (∀ e ∈ D, e.1 ∈ X → e.2 ∈ Y →
        (color (Sum.inl e.1) ^^ color (Sum.inr e.2)) = t e) ∧
      M ⊆ F ∧ (∀ B ∈ M, B.card = 2 ∧ B ⊆ A ∧ ∀ a ∈ B, ∀ b ∈ B, color a = color b) ∧
      (∀ B ∈ M, ∀ B' ∈ M, B ≠ B' → Disjoint B B') ∧ A.card ≤ s+1+M.card := by
  dsimp only
  intro m n F D t hsingle hFcard hPne hXzero hYzero s
  exact ⟨PEqualNP.Outside.L_lib_1644_aux.lower_dir F D t hFcard hPne hXzero hYzero,
    PEqualNP.Outside.L_lib_1644_aux.upper_dir F D t hsingle hPne⟩
