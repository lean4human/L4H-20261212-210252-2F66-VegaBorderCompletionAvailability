import Target

private inductive VegaPart where
  | border : VegaColor → VegaPart
  | cycleX : VegaColor → VegaPart
  | cycleY : VegaColor → VegaPart
  | apexX | apexY
  deriving DecidableEq

private def vegaPart {i : ℕ} : VegaVertex i → VegaPart
  | .red _ => .border .red
  | .blue _ => .border .blue
  | .green _ => .border .green
  | .cycleX c => .cycleX c
  | .cycleY c => .cycleY c
  | .apexX => .apexX
  | .apexY => .apexY

private noncomputable def partSize {n i : ℕ} (f : Fin n → VegaVertex i) (p : VegaPart) : ℕ :=
  {u | vegaPart (f u) = p}.ncard

private theorem part_count {n i : ℕ} (f : Fin n → VegaVertex i)
    (parts : List VegaPart) (distinct : parts.Nodup) :
    {u | vegaPart (f u) ∈ parts}.ncard = (parts.map (partSize f)).sum := by
  induction parts with
  | nil => simp
  | cons part rest ih =>
    obtain ⟨fresh, distinctTail⟩ := List.nodup_cons.mp distinct
    have split : {u | vegaPart (f u) ∈ part :: rest} =
        {u | vegaPart (f u) = part} ∪ {u | vegaPart (f u) ∈ rest} := by
      ext u
      simp
    have disjoint : Disjoint {u | vegaPart (f u) = part} {u | vegaPart (f u) ∈ rest} := by
      refine Set.disjoint_left.mpr ?_
      intro u hu htail
      exact fresh ((show vegaPart (f u) = part from hu) ▸ htail)
    rw [split, Set.ncard_union_eq disjoint, ih distinctTail]
    rfl

private theorem part_border {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    partSize f (.border c) = VegaBorderSize f c := by
  unfold partSize VegaBorderSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart, VegaBorderColor]

private theorem part_cycleX {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    partSize f (.cycleX c) = VegaClassSize f (.cycleX c) := by
  unfold partSize VegaClassSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart]

private theorem part_cycleY {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    partSize f (.cycleY c) = VegaClassSize f (.cycleY c) := by
  unfold partSize VegaClassSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart]

private theorem part_apexX {n i : ℕ} (f : Fin n → VegaVertex i) :
    partSize f .apexX = VegaClassSize f .apexX := by
  unfold partSize VegaClassSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart]

private theorem part_apexY {n i : ℕ} (f : Fin n → VegaVertex i) :
    partSize f .apexY = VegaClassSize f .apexY := by
  unfold partSize VegaClassSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart]

private theorem other_colors {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : VegaColor) :
    x ≠ a ↔ x = b ∨ x = c := by
  cases a <;> cases b <;> cases c <;> cases x <;> simp_all

private theorem all_parts {n i : ℕ} (f : Fin n → VegaVertex i) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    n = partSize f (.border a) + partSize f (.border b) + partSize f (.border c) +
      partSize f (.cycleX a) + partSize f (.cycleX b) + partSize f (.cycleX c) +
      partSize f (.cycleY a) + partSize f (.cycleY b) + partSize f (.cycleY c) +
      partSize f .apexX + partSize f .apexY := by
  let parts : List VegaPart := [.border a, .border b, .border c,
    .cycleX a, .cycleX b, .cycleX c, .cycleY a, .cycleY b, .cycleY c, .apexX, .apexY]
  have distinct : parts.Nodup := by
    cases a <;> cases b <;> cases c <;> first | contradiction | decide
  have complete : {u | vegaPart (f u) ∈ parts} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    change vegaPart (f u) ∈ parts
    have color_mem (d : VegaColor) : d = a ∨ d = b ∨ d = c := by
      by_cases hd : d = a
      · exact Or.inl hd
      · exact Or.inr ((other_colors hab hac hbc d).mp hd)
    cases f u <;> simp [parts, vegaPart, color_mem]
  have counted := part_count f parts distinct
  rw [complete, Set.ncard_univ, Nat.card_fin] at counted
  simpa [parts, Nat.add_assoc] using counted

private theorem degree_count {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (v : VegaVertex i) (parts : List VegaPart) (distinct : parts.Nodup)
    (correct : ∀ u, VegaAdj dY dR v (f u) ↔ vegaPart (f u) ∈ parts) :
    VegaDegree dY dR f v = (parts.map (partSize f)).sum := by
  unfold VegaDegree
  rw [← part_count f parts distinct]
  congr 1
  exact Set.ext correct

private theorem cycleX_degree {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (allowed : ∀ u, VegaAllowed dY dR (f u)) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    VegaDegree dY dR f (.cycleX a) =
      partSize f (.border a) + partSize f (.cycleY b) + partSize f (.cycleY c) + partSize f .apexX := by
  have others (d : VegaColor) : ¬ a = d ↔ b = d ∨ c = d := by
    simpa only [eq_comm, ne_comm] using other_colors hab hac hbc d
  have pattern := degree_count (.cycleX a) [.border a, .cycleY b, .cycleY c, .apexX]
    (by simp [hbc]) (dY := dY) (dR := dR) (f := f) (by
      intro u
      have hu := allowed u
      cases h : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, vegaPart, eq_comm])
  simpa [Nat.add_assoc] using pattern

private theorem cycleY_degree {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (allowed : ∀ u, VegaAllowed dY dR (f u)) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    VegaDegree dY dR f (.cycleY a) =
      partSize f (.border a) + partSize f (.cycleX b) + partSize f (.cycleX c) + partSize f .apexY := by
  have pattern := degree_count (.cycleY a) [.border a, .cycleX b, .cycleX c, .apexY]
    (by simp [hbc]) (dY := dY) (dR := dR) (f := f) (by
      intro u
      have hu := allowed u
      cases h : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, vegaPart,
        other_colors hab hac hbc, Ne.symm, eq_comm])
  simpa [Nat.add_assoc] using pattern

private theorem apexX_degree {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (allowed : ∀ u, VegaAllowed dY dR (f u)) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    VegaDegree dY dR f .apexX =
      partSize f (.cycleX a) + partSize f (.cycleX b) +
      partSize f (.cycleX c) + partSize f .apexY := by
  have pattern := degree_count .apexX [.cycleX a, .cycleX b, .cycleX c, .apexY]
    (by simp [hab, hac, hbc]) (dY := dY) (dR := dR) (f := f) (by
      intro u
      have hu := allowed u
      cases h : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, vegaPart]
      rename_i d
      by_cases hd : d = a
      · exact Or.inl hd
      · exact Or.inr ((other_colors hab hac hbc d).mp hd))
  simpa [Nat.add_assoc] using pattern

private theorem degree_lower {n i : ℕ} {G : SimpleGraph (Fin n)}
    {dY dR : Bool} {f : Fin n → VegaVertex i} (blowup : VegaBlowup G dY dR f)
    (minDegree : OneThirdMinimumDegree G) (v : VegaVertex i) (hv : VegaAllowed dY dR v) :
    (n : ℚ) / 3 < (VegaDegree dY dR f v : ℚ) := by
  obtain ⟨u, hu⟩ := blowup.2.1 v hv
  have equal : G.neighborSet u = {j | VegaAdj dY dR v (f j)} := by
    ext j
    change G.Adj u j ↔ VegaAdj dY dR v (f j)
    simpa only [hu] using blowup.2.2 u j
  have degree : n < 3 * VegaDegree dY dR f v := by
    have h := minDegree u
    rw [equal] at h
    exact h
  have castDegree : (n : ℚ) < 3 * (VegaDegree dY dR f v : ℚ) := by exact_mod_cast degree
  linarith

private theorem border_adjacent {i : ℕ} (hi : 2 ≤ i) (dY dR : Bool)
    {b c : VegaColor} (different : b ≠ c) :
    ∃ u v : VegaVertex i, VegaBorderColor u = some b ∧ VegaBorderColor v = some c ∧
      VegaAdj dY dR u v := by
  let R : VegaVertex i := .red ⟨i - 1, by omega⟩
  let B : VegaVertex i := .blue ⟨i - 1, by omega⟩
  let firstB : VegaVertex i := .blue ⟨0, by omega⟩
  let G : VegaVertex i := .green ⟨0, by omega⟩
  have positiveLast : i - 1 ≠ 0 := by omega
  have rb : VegaAdj dY dR R B := by simp [R, B, VegaAdj, VegaAllowed, VegaForward, positiveLast]
  have rg : VegaAdj dY dR R G := by simp [R, G, VegaAdj, VegaAllowed, VegaForward, Nat.pos_of_ne_zero positiveLast, positiveLast]
  have bg : VegaAdj dY dR firstB G := by simp [firstB, G, VegaAdj, VegaAllowed, VegaForward]
  have symm {u v : VegaVertex i} (hv : VegaAdj dY dR u v) : VegaAdj dY dR v u :=
    ⟨hv.2.1, hv.1, hv.2.2.symm⟩
  cases b <;> cases c
  · contradiction
  · exact ⟨R, B, rfl, rfl, rb⟩
  · exact ⟨R, G, rfl, rfl, rg⟩
  · exact ⟨B, R, rfl, rfl, symm rb⟩
  · contradiction
  · exact ⟨firstB, G, rfl, rfl, bg⟩
  · exact ⟨G, R, rfl, rfl, symm rg⟩
  · exact ⟨G, firstB, rfl, rfl, symm bg⟩
  · contradiction

private theorem border_nb_disjoint {i : ℕ} {dY dR : Bool}
    {u v w : VegaVertex i} {b c : VegaColor}
    (hu : VegaBorderColor u = some b) (hv : VegaBorderColor v = some c)
    (different : b ≠ c) (edge : VegaAdj dY dR u v)
    (uw : VegaAdj dY dR u w) (vw : VegaAdj dY dR v w) : False := by
  have uv := edge.2.2
  have uw' := uw.2.2
  have vw' := vw.2.2
  clear edge uw vw
  cases u <;> cases v <;> cases w <;>
    simp_all [VegaBorderColor, VegaForward] <;> omega

private theorem border_nb_parts {i : ℕ} {dY dR : Bool}
    {u v : VegaVertex i} {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (border : VegaBorderColor u = some b ∨ VegaBorderColor u = some c)
    (adjacent : VegaAdj dY dR u v) :
    vegaPart v ∈ [.border a, .border b, .border c,
      .cycleX b, .cycleY b, .cycleX c, .cycleY c] := by
  have color_mem (d : VegaColor) : d = a ∨ d = b ∨ d = c := by
    by_cases hd : d = a
    · exact Or.inl hd
    · exact Or.inr ((other_colors hab hac hbc d).mp hd)
  have uv := adjacent.2.2
  clear adjacent
  cases u <;> cases v <;> simp_all [VegaBorderColor, VegaForward, vegaPart]

private theorem adjacent_border_degree_sum {n i : ℕ} {dY dR : Bool}
    {f : Fin n → VegaVertex i} {u v : VegaVertex i} {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : VegaBorderColor u = some b) (hv : VegaBorderColor v = some c)
    (adjacent : VegaAdj dY dR u v) :
    VegaDegree dY dR f u + VegaDegree dY dR f v ≤
      partSize f (.border a) + partSize f (.border b) + partSize f (.border c) +
      partSize f (.cycleX b) + partSize f (.cycleY b) +
      partSize f (.cycleX c) + partSize f (.cycleY c) := by
  let A : Set (Fin n) := {x | VegaAdj dY dR u (f x)}
  let B : Set (Fin n) := {x | VegaAdj dY dR v (f x)}
  let parts : List VegaPart := [.border a, .border b, .border c,
    .cycleX b, .cycleY b, .cycleX c, .cycleY c]
  have distinct : parts.Nodup := by simp [parts, hab, hac, hbc]
  have disjoint : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact border_nb_disjoint hu hv hbc adjacent hx hy
  have contained : A ∪ B ⊆ {x | vegaPart (f x) ∈ parts} := by
    intro x hx
    change x ∈ A ∨ x ∈ B at hx
    change vegaPart (f x) ∈ parts
    rcases hx with hx | hx
    · simpa only [parts] using border_nb_parts hab hac hbc (Or.inl hu) hx
    · simpa only [parts] using border_nb_parts hab hac hbc (Or.inr hv) hx
  have compare := Set.ncard_le_ncard contained
  rw [Set.ncard_union_eq disjoint, part_count f parts distinct] at compare
  simpa [A, B, parts, VegaDegree, Nat.add_assoc] using compare

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i hi dY dR f blowup minDegree t j k htj htk hjk
  let w := partSize f
  let D := VegaDegree dY dR f
  let slack := VegaColorSlack dY dR f
  let totalBorders := w (.border t) + w (.border j) + w (.border k)
  let cycles := w (.cycleX j) + w (.cycleY j) + w (.cycleX k) + w (.cycleY k)
  let centers := w .apexX + w .apexY
  simp only [← part_border, ← part_cycleX, ← part_cycleY, ← part_apexX, ← part_apexY]
  change (cycles : ℚ) = 2 * (n : ℚ) / 3 - 2 * w (.border t) - (slack j + slack k) ∧
    2 * (w (.border t) : ℚ) + (slack j + slack k) ≤ totalBorders ∧
    n ≤ 2 * (w (.border t) + cycles + centers)

  have dxT := congrArg (fun z : ℕ => (z : ℚ)) (cycleX_degree blowup.1 htj htk hjk)
  have dxJ := congrArg (fun z : ℕ => (z : ℚ)) (cycleX_degree blowup.1 htj.symm hjk htk)
  have dxK := congrArg (fun z : ℕ => (z : ℚ)) (cycleX_degree blowup.1 htk.symm hjk.symm htj)
  have dyT := congrArg (fun z : ℕ => (z : ℚ)) (cycleY_degree blowup.1 htj htk hjk)
  have dyJ := congrArg (fun z : ℕ => (z : ℚ)) (cycleY_degree blowup.1 htj.symm hjk htk)
  have dyK := congrArg (fun z : ℕ => (z : ℚ)) (cycleY_degree blowup.1 htk.symm hjk.symm htj)
  have dax := congrArg (fun z : ℕ => (z : ℚ)) (apexX_degree blowup.1 htj htk hjk)
  have total := congrArg (fun z : ℕ => (z : ℚ)) (all_parts f htj htk hjk)
  change (D (.cycleX t) : ℚ) = _ at dxT
  change (D (.cycleX j) : ℚ) = _ at dxJ
  change (D (.cycleX k) : ℚ) = _ at dxK
  change (D (.cycleY t) : ℚ) = _ at dyT
  change (D (.cycleY j) : ℚ) = _ at dyJ
  change (D (.cycleY k) : ℚ) = _ at dyK
  change (D .apexX : ℚ) = _ at dax
  push_cast at dxT dxJ dxK dyT dyJ dyK dax total
  have pxT : (n : ℚ) / 3 < (D (.cycleX t) : ℚ) := degree_lower blowup minDegree _ trivial
  have pxJ : (n : ℚ) / 3 < (D (.cycleX j) : ℚ) := degree_lower blowup minDegree _ trivial
  have pxK : (n : ℚ) / 3 < (D (.cycleX k) : ℚ) := degree_lower blowup minDegree _ trivial
  have pyT : (n : ℚ) / 3 < (D (.cycleY t) : ℚ) := degree_lower blowup minDegree _ trivial
  have pax : (n : ℚ) / 3 < (D .apexX : ℚ) := degree_lower blowup minDegree _ trivial
  have slack_formula (c : VegaColor) : slack c =
      (D (.cycleX c) : ℚ) + D (.cycleY c) - 2 * (n : ℚ) / 3 := by
    dsimp [slack, VegaColorSlack, VegaSlack, D]
    ring
  have cycle_formula : (cycles : ℚ) =
      2 * (n : ℚ) / 3 - 2 * w (.border t) - (slack j + slack k) := by
    dsimp [cycles, w]
    push_cast
    linarith only [slack_formula j, slack_formula k, dxJ, dxK, dyJ, dyK, total]
  have slack_sum : slack t + slack j + slack k = (centers : ℚ) := by
    dsimp [centers, w]
    push_cast
    linarith only [slack_formula t, slack_formula j, slack_formula k,
      dxT, dxJ, dxK, dyT, dyJ, dyK, total]
  have border_upper : (totalBorders : ℚ) ≤ (n : ℚ) / 3 + centers := by
    dsimp [totalBorders, centers, w]
    push_cast
    have y_nonnegative : 0 ≤ (partSize f .apexY : ℚ) := by positivity
    linarith only [total, dxT, dxJ, dxK, dax, pxT, pxJ, pxK, pax, y_nonnegative]

  obtain ⟨u, v, hu, hv, adjacent⟩ := border_adjacent hi dY dR hjk
  have bounds := adjacent_border_degree_sum (f := f) htj htk hjk hu hv adjacent
  have bord_deg : (D u : ℚ) + D v ≤ (totalBorders : ℚ) + cycles := by
    dsimp [D, totalBorders, cycles, w]
    push_cast
    exact_mod_cast (show VegaDegree dY dR f u + VegaDegree dY dR f v ≤ _ from by
      omega)
  have pu : (n : ℚ) / 3 < (D u : ℚ) := degree_lower blowup minDegree u adjacent.1
  have pv : (n : ℚ) / 3 < (D v : ℚ) := degree_lower blowup minDegree v adjacent.2.1
  have border_lower : 2 * (w (.border t) : ℚ) + (slack j + slack k) ≤ totalBorders := by
    linarith only [cycle_formula, bord_deg, pu, pv]
  refine ⟨cycle_formula, border_lower, ?_⟩
  have enough : (n : ℚ) ≤ 2 * ((w (.border t) : ℚ) + cycles + centers) := by
    linarith only [border_lower, border_upper, cycle_formula, slack_sum, slack_formula t, pxT, pyT]
  exact_mod_cast enough
