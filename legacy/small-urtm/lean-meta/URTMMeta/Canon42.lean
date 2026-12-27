/-
  状態の並べ替えによる正規形（全類の覆いの部品）。**手書き**（`sort4` の 24 通りの候補は機械的に並べた）。

  行 q（状態 q の 2 欄）の「署名」は、行き先の状態名に依らない部分（規則の有無、書く記号、向き）。
  どの符号も、状態を並べ替えると署名が行の順に単調になる（`exists_sorted`）。可逆性・長さ・欄の上限は
  並べ替えで保たれるので、`AllCodes` は「署名が単調な符号だけ」について示せば足りる（`allCodes_of_good`）。

  範囲: 正規形への帰着だけ。`Good` な符号すべてで停止が判定できることは**証明していない**（仮定 H のまま）。
  署名が同じ行があると、同じ軌道の符号が複数 `Good` になる（数え落としではなく重複。害はない）。
-/
import URTMMeta.Sym42
import URTMMeta.Cover42

namespace URTM.Cover
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted

/-- 0, 1, 2, 3 の並べ替え 24 個。σ は「新しい行 i に古い行 σ[i] を置く」と読む。 -/
def perms : List (List Nat) := [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1], [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0], [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0], [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

/-- 逆の並べ替え。 -/
def pinv (σ : List Nat) : List Nat := [idx σ 0, idx σ 1, idx σ 2, idx σ 3]

/-- 並べ替え σ の符号への作用: 新しい状態 `idx σ q`（σ の中の q の位置）に、古い状態 q の行を置く。 -/
def actP (σ : List Nat) (es : List Nat) : List Nat := act (idx σ) (idx (pinv σ)) es

set_option maxRecDepth 100000 in
theorem perms_ok : ∀ σ ∈ perms, ∀ q, q < 4 →
    idx σ q < 4 ∧ idx (pinv σ) (idx σ q) = q ∧ idx (pinv σ) q < 4 ∧ idx σ (idx (pinv σ) q) = q ∧
      idx (pinv σ) q = σ.getD q 0 := by decide

set_option maxRecDepth 100000 in
theorem perms_small : ∀ σ ∈ perms, σ.length = 4 ∧ ∀ x ∈ σ, x < 4 := by decide

theorem perms_big {σ : List Nat} (hσ : σ ∈ perms) (q : Nat) (hq : 4 ≤ q) : 4 ≤ idx σ q := by
  obtain ⟨hl, hx⟩ := perms_small σ hσ
  have hn : q ∉ σ := fun h => absurd (hx q h) (by omega)
  rw [idx_of_not_mem σ q hn, hl]

/-- 4 つの鍵は、ある並べ替えで単調に並ぶ。 -/
theorem sort4 (K : Nat → Nat) : ∃ σ ∈ perms,
    K (σ.getD 0 0) ≤ K (σ.getD 1 0) ∧ K (σ.getD 1 0) ≤ K (σ.getD 2 0) ∧
      K (σ.getD 2 0) ≤ K (σ.getD 3 0) := by
  rcases Nat.le_total (K 0) (K 1) with h01 | h01 <;>
  rcases Nat.le_total (K 0) (K 2) with h02 | h02 <;>
  rcases Nat.le_total (K 0) (K 3) with h03 | h03 <;>
  rcases Nat.le_total (K 1) (K 2) with h12 | h12 <;>
  rcases Nat.le_total (K 1) (K 3) with h13 | h13 <;>
  rcases Nat.le_total (K 2) (K 3) with h23 | h23 <;>
  first
    | exact ⟨[0, 1, 2, 3], by decide, (by omega : K 0 ≤ K 1 ∧ K 1 ≤ K 2 ∧ K 2 ≤ K 3)⟩
    | exact ⟨[0, 1, 3, 2], by decide, (by omega : K 0 ≤ K 1 ∧ K 1 ≤ K 3 ∧ K 3 ≤ K 2)⟩
    | exact ⟨[0, 2, 1, 3], by decide, (by omega : K 0 ≤ K 2 ∧ K 2 ≤ K 1 ∧ K 1 ≤ K 3)⟩
    | exact ⟨[0, 2, 3, 1], by decide, (by omega : K 0 ≤ K 2 ∧ K 2 ≤ K 3 ∧ K 3 ≤ K 1)⟩
    | exact ⟨[0, 3, 1, 2], by decide, (by omega : K 0 ≤ K 3 ∧ K 3 ≤ K 1 ∧ K 1 ≤ K 2)⟩
    | exact ⟨[0, 3, 2, 1], by decide, (by omega : K 0 ≤ K 3 ∧ K 3 ≤ K 2 ∧ K 2 ≤ K 1)⟩
    | exact ⟨[1, 0, 2, 3], by decide, (by omega : K 1 ≤ K 0 ∧ K 0 ≤ K 2 ∧ K 2 ≤ K 3)⟩
    | exact ⟨[1, 0, 3, 2], by decide, (by omega : K 1 ≤ K 0 ∧ K 0 ≤ K 3 ∧ K 3 ≤ K 2)⟩
    | exact ⟨[1, 2, 0, 3], by decide, (by omega : K 1 ≤ K 2 ∧ K 2 ≤ K 0 ∧ K 0 ≤ K 3)⟩
    | exact ⟨[1, 2, 3, 0], by decide, (by omega : K 1 ≤ K 2 ∧ K 2 ≤ K 3 ∧ K 3 ≤ K 0)⟩
    | exact ⟨[1, 3, 0, 2], by decide, (by omega : K 1 ≤ K 3 ∧ K 3 ≤ K 0 ∧ K 0 ≤ K 2)⟩
    | exact ⟨[1, 3, 2, 0], by decide, (by omega : K 1 ≤ K 3 ∧ K 3 ≤ K 2 ∧ K 2 ≤ K 0)⟩
    | exact ⟨[2, 0, 1, 3], by decide, (by omega : K 2 ≤ K 0 ∧ K 0 ≤ K 1 ∧ K 1 ≤ K 3)⟩
    | exact ⟨[2, 0, 3, 1], by decide, (by omega : K 2 ≤ K 0 ∧ K 0 ≤ K 3 ∧ K 3 ≤ K 1)⟩
    | exact ⟨[2, 1, 0, 3], by decide, (by omega : K 2 ≤ K 1 ∧ K 1 ≤ K 0 ∧ K 0 ≤ K 3)⟩
    | exact ⟨[2, 1, 3, 0], by decide, (by omega : K 2 ≤ K 1 ∧ K 1 ≤ K 3 ∧ K 3 ≤ K 0)⟩
    | exact ⟨[2, 3, 0, 1], by decide, (by omega : K 2 ≤ K 3 ∧ K 3 ≤ K 0 ∧ K 0 ≤ K 1)⟩
    | exact ⟨[2, 3, 1, 0], by decide, (by omega : K 2 ≤ K 3 ∧ K 3 ≤ K 1 ∧ K 1 ≤ K 0)⟩
    | exact ⟨[3, 0, 1, 2], by decide, (by omega : K 3 ≤ K 0 ∧ K 0 ≤ K 1 ∧ K 1 ≤ K 2)⟩
    | exact ⟨[3, 0, 2, 1], by decide, (by omega : K 3 ≤ K 0 ∧ K 0 ≤ K 2 ∧ K 2 ≤ K 1)⟩
    | exact ⟨[3, 1, 0, 2], by decide, (by omega : K 3 ≤ K 1 ∧ K 1 ≤ K 0 ∧ K 0 ≤ K 2)⟩
    | exact ⟨[3, 1, 2, 0], by decide, (by omega : K 3 ≤ K 1 ∧ K 1 ≤ K 2 ∧ K 2 ≤ K 0)⟩
    | exact ⟨[3, 2, 0, 1], by decide, (by omega : K 3 ≤ K 2 ∧ K 2 ≤ K 0 ∧ K 0 ≤ K 1)⟩
    | exact ⟨[3, 2, 1, 0], by decide, (by omega : K 3 ≤ K 2 ∧ K 2 ≤ K 1 ∧ K 1 ≤ K 0)⟩

/-- 欄の署名: 規則なしは 0、そうでなければ 1 +（書く記号と向き）。行き先の状態名に依らない。 -/
def sigE (e : Nat) : Nat := if e = 0 then 0 else 1 + (e - 1) % 6

/-- 行の署名。 -/
def rowsig (es : List Nat) (q : Nat) : Nat :=
  sigE (es.getD (2 * q) 0) * 7 + sigE (es.getD (2 * q + 1) 0)

/-- 行の署名が行の順に単調。 -/
def Sorted4 (es : List Nat) : Prop :=
  rowsig es 0 ≤ rowsig es 1 ∧ rowsig es 1 ≤ rowsig es 2 ∧ rowsig es 2 ≤ rowsig es 3

theorem sigE_renE (f : Nat → Nat) (e : Nat) : sigE (renE f e) = sigE e := by
  by_cases he : e = 0
  · subst he
    rfl
  · have hr := renE_ne (f := f) he
    have hne : renE f e ≠ 0 := by rw [hr]; omega
    unfold sigE
    rw [if_neg hne, if_neg he, hr]
    omega

theorem rowsig_act (f g : Nat → Nat) (es : List Nat) (q : Nat) (hq : q < 4) :
    rowsig (act f g es) q = rowsig es (g q) := by
  unfold rowsig
  rw [act_getD, act_getD]
  have h1 : 2 * q < 8 := by omega
  have h2 : 2 * q + 1 < 8 := by omega
  have d1 : 2 * q / 2 = q := by omega
  have m1 : 2 * q % 2 = 0 := by omega
  have d2 : (2 * q + 1) / 2 = q := by omega
  have m2 : (2 * q + 1) % 2 = 1 := by omega
  rw [if_pos h1, if_pos h2, d1, m1, d2, m2, sigE_renE, sigE_renE, Nat.add_zero]

/-- **どの符号も、状態を並べ替えると行の署名が単調になる。** -/
theorem exists_sorted (es : List Nat) : ∃ σ ∈ perms, Sorted4 (actP σ es) := by
  obtain ⟨σ, hσ, h1, h2, h3⟩ := sort4 (rowsig es)
  have ok := perms_ok σ hσ
  refine ⟨σ, hσ, ?_⟩
  unfold Sorted4 actP
  rw [rowsig_act _ _ es 0 (by omega), rowsig_act _ _ es 1 (by omega), rowsig_act _ _ es 2 (by omega),
    rowsig_act _ _ es 3 (by omega), (ok 0 (by omega)).2.2.2.2, (ok 1 (by omega)).2.2.2.2,
    (ok 2 (by omega)).2.2.2.2, (ok 3 (by omega)).2.2.2.2]
  exact ⟨h1, h2, h3⟩

theorem length_act (f g : Nat → Nat) (es : List Nat) : (act f g es).length = 8 :=
  length_listFrom _ 8 0

theorem getD_lt25 {es : List Nat} (hlt : ∀ e ∈ es, e < 25) (j : Nat) : es.getD j 0 < 25 := by
  by_cases hj : j < es.length
  · exact hlt _ (getD_mem' es j hj)
  · rw [getD_ge es j (Nat.le_of_not_lt hj)]
    omega

theorem renE_lt25 {f : Nat → Nat} (hf : ∀ q, q < 4 → f q < 4) {e : Nat} (he : e < 25) :
    renE f e < 25 := by
  by_cases h0 : e = 0
  · subst h0
    show (0 : Nat) < 25
    omega
  · rw [renE_ne h0]
    have := hf ((e - 1) / 6) (by omega)
    omega

theorem lt25_act {f g : Nat → Nat} (hf : ∀ q, q < 4 → f q < 4) {es : List Nat}
    (hlt : ∀ e ∈ es, e < 25) : ∀ e ∈ act f g es, e < 25 := by
  intro e he
  obtain ⟨j, rfl⟩ := mem_listFrom _ 8 0 e he
  exact renE_lt25 hf (getD_lt25 hlt _)

/-- 0 でない欄の五つ組は、表の要素。 -/
theorem entQ_mem_tableFrom : ∀ (es : List Nat) (i j : Nat), es.getD j 0 ≠ 0 →
    entQ (i + j) (es.getD j 0) ∈ tableFrom i es
  | [], _, _, h => absurd rfl h
  | e :: es, i, 0, h => by
    have he : e ≠ 0 := h
    simp [tableFrom, he]
  | e :: es, i, j + 1, h => by
    have ih := entQ_mem_tableFrom es (i + 1) j h
    have ej : i + (j + 1) = i + 1 + j := by omega
    rw [ej]
    by_cases he : e = 0
    · simpa [tableFrom, he] using ih
    · have : tableFrom i (e :: es) = entQ i e :: tableFrom (i + 1) es := by simp [tableFrom, he]
      rw [this]
      exact List.mem_cons_of_mem _ ih

/-- **可逆性は状態の並べ替えで保たれる。** -/
theorem rev_act {f g : Nat → Nat} (hfg : ∀ q, q < 4 → f q < 4 ∧ g (f q) = q)
    (hgf : ∀ q, q < 4 → g q < 4 ∧ f (g q) = q) {es : List Nat} (hlt : ∀ e ∈ es, e < 25)
    (hrev : Spec.Reversible (tableOf es)) : Spec.Reversible (tableOf (act f g es)) := by
  have key : ∀ r' ∈ tableOf (act f g es), ∃ j, j < 8 ∧
      es.getD (2 * g (j / 2) + j % 2) 0 ≠ 0 ∧
      r' = entQ j (renE f (es.getD (2 * g (j / 2) + j % 2) 0)) := by
    intro r' h
    obtain ⟨j, hne, e⟩ := mem_tableFrom' _ 0 r' h
    rw [Nat.zero_add, act_getD] at e
    rw [act_getD] at hne
    by_cases hj : j < 8
    · rw [if_pos hj] at e hne
      refine ⟨j, hj, ?_, e⟩
      intro h0
      apply hne
      rw [h0]
      rfl
    · rw [if_neg hj] at hne
      exact absurd rfl hne
  intro r1' h1 r2' h2 hne hqq
  obtain ⟨j1, hj1, n1, rfl⟩ := key r1' h1
  obtain ⟨j2, hj2, n2, rfl⟩ := key r2' h2
  have m1 := entQ_mem_tableFrom es 0 _ n1
  have m2 := entQ_mem_tableFrom es 0 _ n2
  rw [Nat.zero_add] at m1 m2
  have b1 := getD_lt25 hlt (2 * g (j1 / 2) + j1 % 2)
  have b2 := getD_lt25 hlt (2 * g (j2 / 2) + j2 % 2)
  have r1 := renE_ne (f := f) n1
  have r2 := renE_ne (f := f) n2
  have hq1 := hfg ((es.getD (2 * g (j1 / 2) + j1 % 2) 0 - 1) / 6) (by omega)
  have hq2 := hfg ((es.getD (2 * g (j2 / 2) + j2 % 2) 0 - 1) / 6) (by omega)
  have hff : f ((es.getD (2 * g (j1 / 2) + j1 % 2) 0 - 1) / 6) =
      f ((es.getD (2 * g (j2 / 2) + j2 % 2) 0 - 1) / 6) := by
    have : (renE f (es.getD (2 * g (j1 / 2) + j1 % 2) 0) - 1) / 6 =
        (renE f (es.getD (2 * g (j2 / 2) + j2 % 2) 0) - 1) / 6 := hqq
    rw [r1, r2] at this
    omega
  have hqe : (es.getD (2 * g (j1 / 2) + j1 % 2) 0 - 1) / 6 =
      (es.getD (2 * g (j2 / 2) + j2 % 2) 0 - 1) / 6 := by
    rw [← hq1.2, ← hq2.2, hff]
  have hne' : entQ (2 * g (j1 / 2) + j1 % 2) (es.getD (2 * g (j1 / 2) + j1 % 2) 0) ≠
      entQ (2 * g (j2 / 2) + j2 % 2) (es.getD (2 * g (j2 / 2) + j2 % 2) 0) := by
    intro e
    have ep : (2 * g (j1 / 2) + j1 % 2) / 2 = (2 * g (j2 / 2) + j2 % 2) / 2 := congrArg Quint.p e
    have es' : (2 * g (j1 / 2) + j1 % 2) % 2 = (2 * g (j2 / 2) + j2 % 2) % 2 := congrArg Quint.s e
    have eg : g (j1 / 2) = g (j2 / 2) := by omega
    have g1 := hgf (j1 / 2) (by omega)
    have g2 := hgf (j2 / 2) (by omega)
    have ed : j1 / 2 = j2 / 2 := by rw [← g1.2, ← g2.2, eg]
    have ej : j1 = j2 := by omega
    apply hne
    rw [ej]
  obtain ⟨hd, ht⟩ := hrev _ m1 _ m2 hne' hqe
  have hd' : dirOf ((es.getD (2 * g (j1 / 2) + j1 % 2) 0 - 1) % 3) =
      dirOf ((es.getD (2 * g (j2 / 2) + j2 % 2) 0 - 1) % 3) := hd
  have ht' : (es.getD (2 * g (j1 / 2) + j1 % 2) 0 - 1) % 6 / 3 ≠
      (es.getD (2 * g (j2 / 2) + j2 % 2) 0 - 1) % 6 / 3 := ht
  have a1 : (renE f (es.getD (2 * g (j1 / 2) + j1 % 2) 0) - 1) % 3 =
      (es.getD (2 * g (j1 / 2) + j1 % 2) 0 - 1) % 3 := by rw [r1]; omega
  have a2 : (renE f (es.getD (2 * g (j2 / 2) + j2 % 2) 0) - 1) % 3 =
      (es.getD (2 * g (j2 / 2) + j2 % 2) 0 - 1) % 3 := by rw [r2]; omega
  have c1 : (renE f (es.getD (2 * g (j1 / 2) + j1 % 2) 0) - 1) % 6 / 3 =
      (es.getD (2 * g (j1 / 2) + j1 % 2) 0 - 1) % 6 / 3 := by rw [r1]; omega
  have c2 : (renE f (es.getD (2 * g (j2 / 2) + j2 % 2) 0) - 1) % 6 / 3 =
      (es.getD (2 * g (j2 / 2) + j2 % 2) 0 - 1) % 6 / 3 := by rw [r2]; omega
  refine ⟨?_, ?_⟩
  · show dirOf ((renE f (es.getD (2 * g (j1 / 2) + j1 % 2) 0) - 1) % 3) =
      dirOf ((renE f (es.getD (2 * g (j2 / 2) + j2 % 2) 0) - 1) % 3)
    rw [a1, a2]
    exact hd'
  · show (renE f (es.getD (2 * g (j1 / 2) + j1 % 2) 0) - 1) % 6 / 3 ≠
      (renE f (es.getD (2 * g (j2 / 2) + j2 % 2) 0) - 1) % 6 / 3
    rw [c1, c2]
    exact ht'

/-- 正規形の符号: 長さ 8、各欄 25 未満、表が可逆、行の署名が単調。 -/
def Good (es : List Nat) : Prop :=
  es.length = 8 ∧ (∀ e ∈ es, e < 25) ∧ Spec.Reversible (tableOf es) ∧ Sorted4 es

/-- **正規形への帰着**: `Good` な符号すべてで停止が判定できれば、`AllCodes`。 -/
theorem allCodes_of_good (H : ∀ es, Good es → DecOn 1 (tableOf es)) : AllCodes := by
  intro es hlen hlt hrev
  obtain ⟨σ, hσ, hs⟩ := exists_sorted es
  have ok := perms_ok σ hσ
  refine decOn_act (idx_primrec σ) (fun q hq => ⟨(ok q hq).1, (ok q hq).2.1⟩) (perms_big hσ) hlen
    (H _ ⟨length_act _ _ es, lt25_act (fun q hq => (ok q hq).1) hlt, ?_, hs⟩)
  exact rev_act (fun q hq => ⟨(ok q hq).1, (ok q hq).2.1⟩)
    (fun q hq => ⟨(ok q hq).2.2.1, (ok q hq).2.2.2.1⟩) hlt hrev

end URTM.Cover

#print axioms URTM.Cover.exists_sorted
#print axioms URTM.Cover.rev_act
#print axioms URTM.Cover.allCodes_of_good
