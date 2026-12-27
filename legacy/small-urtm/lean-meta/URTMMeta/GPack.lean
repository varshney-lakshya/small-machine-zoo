/-
  T34 の証明書を自然数に詰めた表現。**手書き**。

  `Ghost.lean` の `GCert` は入れ子のリストで表を持つ。束ねて大量に検査するときは、リストのリテラルの読み込みが
  時間の大半になる（2026-12-19 の計測では左右 4 状態の証明書 200 台で 38 秒。計測用のファイルはリポジトリに無い）。ここでは表を 1 つの自然数に b ビットずつ詰め、
  `fld b x i`（i 番目の b ビット）で読む。一般定理 `decOn_ghost` は関数についての主張なので、そのまま使える。

    * `no_URTMStrict_pcert : C.Valid σ U → ¬ IsUTMStrict U`

  範囲: 証明書 1 つについての主張。どの機械に証明書があるかは計算で、Lean の主張ではない。
-/
import URTMMeta.Ghost

namespace URTM.Ghost
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted

/-- 自然数 x を b ビットずつに区切ったときの i 番目。 -/
def fld (b x i : Nat) : Nat := (x >>> (b * i)) % 2 ^ b

structure PCert where
  b : Nat
  qn : Nat
  nL : Nat
  nR : Nat
  kL : Nat
  kR : Nat
  wm : Nat
  gm : Nat
  dL : Nat
  dR : Nat
  pL : Nat
  iL : Nat
  pR : Nat
  iR : Nat
  vL : Nat
  vR : Nat
  st : Nat
  tab : Nat

def PCert.δL (C : PCert) (l s : Nat) : Nat := fld C.b C.dL (2 * l + s)
def PCert.δR (C : PCert) (l s : Nat) : Nat := fld C.b C.dR (2 * l + s)
def PCert.PL (C : PCert) (s a : Nat) : Nat := fld C.b C.pL (2 * a + s)
def PCert.IL (C : PCert) (s a : Nat) : Nat := fld C.b C.iL (2 * a + s)
def PCert.PR (C : PCert) (s a : Nat) : Nat := fld C.b C.pR (2 * a + s)
def PCert.IR (C : PCert) (s a : Nat) : Nat := fld C.b C.iR (2 * a + s)
def PCert.wL (C : PCert) (l a s : Nat) : Nat := fld C.b C.vL ((l * C.kL + a) * 2 + s)
def PCert.wR (C : PCert) (l a s : Nat) : Nat := fld C.b C.vR ((l * C.kR + a) * 2 + s)

def PCert.ent (C : PCert) : NF Nat := fun q s l r a b =>
  fld C.b C.tab (((((q * 2 + s) * C.nL + l) * C.nR + r) * C.kL + a) * C.kR + b)

def PCert.dead (C : PCert) : NF Bool := fun q s l r a b => C.ent q s l r a b == 2
def PCert.imm (C : PCert) : NF Bool := fun q s l r a b => C.ent q s l r a b == 1
def PCert.g (C : PCert) : NF Nat := fun q s l r a b => min (C.ent q s l r a b - 3) C.gm
def PCert.sa (C : PCert) (q s : Nat) : Nat := fld C.b C.st ((q * 2 + s) * 2)
def PCert.sb (C : PCert) (q s : Nat) : Nat := fld C.b C.st ((q * 2 + s) * 2 + 1)

def PCert.ImmAt (σ : Nat) (U : List Quint) (C : PCert) (q s l r : Nat) : Prop :=
  ∀ a, a < C.kL → ∀ b, b < C.kR → C.imm q s l r a b = true →
    (find? U q (if s = 0 then 0 else σ)).isSome = true

def PCert.ImmOk (σ : Nat) (U : List Quint) (C : PCert) : Prop :=
  ∀ q, q < C.qn → ∀ s, s < 2 → ∀ l, l < C.nL → ∀ r, r < C.nR → C.ImmAt σ U q s l r

def PCert.StartOk (C : PCert) : Prop :=
  ∀ q, q < C.qn → ∀ s, s < 2 → C.sa q s < C.kL ∧ C.sb q s < C.kR

def PCert.LiveOk (C : PCert) : Prop :=
  ∀ q, q < C.qn → ∀ s, s < 2 → ∀ l, l < C.nL → ∀ r, r < C.nR →
    C.dead q s l r (C.sa q s) (C.sb q s) = false

def PCert.Valid (σ : Nat) (U : List Quint) (C : PCert) : Prop :=
  Deterministic U ∧ (∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ)) ∧
  GAutOk C.nL C.kL C.δL C.PL C.IL C.wL C.wm ∧
  GAutOk C.nR C.kR C.δR C.PR C.IR C.wR C.wm ∧
  (∀ r ∈ U, GRuleOk C.nL C.nR C.kL C.kR C.δL C.PL C.IL C.wL C.δR C.PR C.IR C.wR
    C.dead C.imm C.g r) ∧
  C.ImmOk σ U ∧ C.StartOk ∧ C.LiveOk ∧
  C.tab < 2 ^ (C.b * (C.qn * 2 * C.nL * C.nR * C.kL * C.kR)) ∧ C.st < 2 ^ (C.b * (C.qn * 4))

instance (σ : Nat) (U : List Quint) (C : PCert) (q s l r : Nat) :
    Decidable (C.ImmAt σ U q s l r) := by
  unfold PCert.ImmAt
  infer_instance

instance (σ : Nat) (U : List Quint) (C : PCert) : Decidable (C.ImmOk σ U) := by
  unfold PCert.ImmOk
  infer_instance

instance (C : PCert) : Decidable C.StartOk := by
  unfold PCert.StartOk
  infer_instance

instance (C : PCert) : Decidable C.LiveOk := by
  unfold PCert.LiveOk
  infer_instance

instance (σ : Nat) (U : List Quint) (C : PCert) : Decidable (C.Valid σ U) := by
  unfold PCert.Valid
  infer_instance

theorem fld_zero {b x i : Nat} (h : x < 2 ^ (b * i)) : fld b x i = 0 := by
  unfold fld
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  exact Nat.zero_mod _

/-- 状態が qn 以上の節点の値は 0（表の外）。 -/
theorem PCert.ent_zero {C : PCert}
    (ht : C.tab < 2 ^ (C.b * (C.qn * 2 * C.nL * C.nR * C.kL * C.kR))) (q s l r a b : Nat)
    (hq : C.qn ≤ q) : C.ent q s l r a b = 0 := by
  have h1 : C.qn * 2 ≤ q * 2 + s := by omega
  have h2 : C.qn * 2 * C.nL ≤ (q * 2 + s) * C.nL + l :=
    Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_add_right _ _)
  have h3 : C.qn * 2 * C.nL * C.nR ≤ ((q * 2 + s) * C.nL + l) * C.nR + r :=
    Nat.le_trans (Nat.mul_le_mul_right _ h2) (Nat.le_add_right _ _)
  have h4 : C.qn * 2 * C.nL * C.nR * C.kL ≤ (((q * 2 + s) * C.nL + l) * C.nR + r) * C.kL + a :=
    Nat.le_trans (Nat.mul_le_mul_right _ h3) (Nat.le_add_right _ _)
  have h5 : C.qn * 2 * C.nL * C.nR * C.kL * C.kR ≤
      ((((q * 2 + s) * C.nL + l) * C.nR + r) * C.kL + a) * C.kR + b :=
    Nat.le_trans (Nat.mul_le_mul_right _ h4) (Nat.le_add_right _ _)
  have h6 : 2 ^ (C.b * (C.qn * 2 * C.nL * C.nR * C.kL * C.kR)) ≤
      2 ^ (C.b * (((((q * 2 + s) * C.nL + l) * C.nR + r) * C.kL + a) * C.kR + b)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ h5)
  exact fld_zero (Nat.lt_of_lt_of_le ht h6)

theorem PCert.st_zero {C : PCert} (hs : C.st < 2 ^ (C.b * (C.qn * 4))) (q s i : Nat)
    (hq : C.qn ≤ q) : fld C.b C.st ((q * 2 + s) * 2 + i) = 0 := by
  have h1 : C.qn * 4 ≤ (q * 2 + s) * 2 + i := by omega
  exact fld_zero (Nat.lt_of_lt_of_le hs
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ h1)))

/-- **詰めた証明書からの非万能性。** -/
theorem no_URTMStrict_pcert {U : List Quint} {σ : Nat} {C : PCert} (h : C.Valid σ U) :
    ¬ IsUTMStrict U := by
  obtain ⟨hdet, sym, hL, hR, hrule, himm, hst, hdead, htab, hstb⟩ := h
  apply not_isUTMStrict_of_decOn hdet sym
  refine decOn_ghost (Gm := C.gm) hL hR (fun r hr => (sym r hr).2) hrule ?_
    (fun q s l r a b => Nat.min_le_right _ _) ?_
  · intro q s l r a b hs hl hr ha hb hi
    by_cases hq : q < C.qn
    · exact himm q hq s hs l hl r hr a ha b hb hi
    · exfalso
      have e := PCert.ent_zero htab q s l r a b (Nat.le_of_not_lt hq)
      have hi' : (C.ent q s l r a b == 1) = true := hi
      rw [e] at hi'
      exact absurd hi' (by decide)
  · intro q s l r hs hl hr
    refine ⟨C.sa q s, C.sb q s, ?_, ?_, ?_⟩
    · by_cases hq : q < C.qn
      · exact (hst q hq s hs).1
      · have e : C.sa q s = 0 := PCert.st_zero hstb q s 0 (Nat.le_of_not_lt hq)
        rw [e]
        exact hL.2.1.1
    · by_cases hq : q < C.qn
      · exact (hst q hq s hs).2
      · have e : C.sb q s = 0 := PCert.st_zero hstb q s 1 (Nat.le_of_not_lt hq)
        rw [e]
        exact hR.2.1.1
    · by_cases hq : q < C.qn
      · exact hdead q hq s hs l hl r hr
      · show (C.ent q s l r (C.sa q s) (C.sb q s) == 2) = false
        rw [PCert.ent_zero htab q s l r _ _ (Nat.le_of_not_lt hq)]
        rfl

end URTM.Ghost

#print axioms URTM.Ghost.no_URTMStrict_pcert
