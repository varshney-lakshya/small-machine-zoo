/-
  T34 の証明書の、大きい表向けの詰め方。**手書き**。

  `GPack.lean` の `PCert` は表を 1 つの自然数に詰める。左右のオートマトンの状態数が数百になると、その数は
  数万桁になり、`fld` で 1 個読むたびに同じ大きさの中間値ができる。ここでは表を二分木の葉に小分けにして持つ
  （葉 1 枚が `ch` 個ぶんの自然数）。読むときに触る自然数は葉 1 枚だけになる。

  一般定理 `decOn_ghost` は関数についての主張なので、木の形や葉の中身についての仮定は要らない。
  状態が `qn` 以上の節点の値は、表を読まずに 0 と決める。

    * `decOn_tcert : C.Valid σ U → DecOn σ U`
    * `no_URTMStrict_tcert : C.Valid σ U → ¬ IsUTMStrict U`
    * `decOn_tcert_box`: 同じ結論を、左右の要約の長方形ごとの条件 `C.Box` から出す形

  カーネルは 1 つの定理を検査するあいだ、途中の項をためこむ。節点が数千を超える証明書では、条件を長方形
  `[l0, l0 + nl) × [r0, r0 + nr)` ごとの小さい定理に分けて検査し、`box_joinL`・`box_joinR` でつなぐ。

  範囲: 証明書 1 つについての主張。どの機械に証明書があるかは計算で、Lean の主張ではない。
-/
import URTMMeta.GPack

namespace URTM.Ghost
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted

/-- 自然数を葉に持つ二分木。 -/
inductive BT where
  | leaf (x : Nat) : BT
  | node (l r : BT) : BT

/-- 添字の下の桁から順に、偶数なら左、奇数なら右へ進んで着いた葉の値。 -/
def BT.get : BT → Nat → Nat
  | .leaf x, _ => x
  | .node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

/-- 木 t に b ビットずつ、葉 1 枚に ch 個詰めた表の i 番目。 -/
def tfld (b ch : Nat) (t : BT) (i : Nat) : Nat := fld b (t.get (i / ch)) (i % ch)

structure TCert where
  b : Nat
  ch : Nat
  qn : Nat
  nL : Nat
  nR : Nat
  kL : Nat
  kR : Nat
  wm : Nat
  gm : Nat
  dL : BT
  dR : BT
  pL : BT
  iL : BT
  pR : BT
  iR : BT
  vL : BT
  vR : BT
  st : BT
  tab : BT

def TCert.δL (C : TCert) (l s : Nat) : Nat := tfld C.b C.ch C.dL (2 * l + s)
def TCert.δR (C : TCert) (l s : Nat) : Nat := tfld C.b C.ch C.dR (2 * l + s)
def TCert.PL (C : TCert) (s a : Nat) : Nat := tfld C.b C.ch C.pL (2 * a + s)
def TCert.IL (C : TCert) (s a : Nat) : Nat := tfld C.b C.ch C.iL (2 * a + s)
def TCert.PR (C : TCert) (s a : Nat) : Nat := tfld C.b C.ch C.pR (2 * a + s)
def TCert.IR (C : TCert) (s a : Nat) : Nat := tfld C.b C.ch C.iR (2 * a + s)
def TCert.wL (C : TCert) (l a s : Nat) : Nat := tfld C.b C.ch C.vL ((l * C.kL + a) * 2 + s)
def TCert.wR (C : TCert) (l a s : Nat) : Nat := tfld C.b C.ch C.vR ((l * C.kR + a) * 2 + s)

def TCert.ent (C : TCert) : NF Nat := fun q s l r a b =>
  if q < C.qn then
    tfld C.b C.ch C.tab (((((q * 2 + s) * C.nL + l) * C.nR + r) * C.kL + a) * C.kR + b)
  else 0

def TCert.dead (C : TCert) : NF Bool := fun q s l r a b => C.ent q s l r a b == 2
def TCert.imm (C : TCert) : NF Bool := fun q s l r a b => C.ent q s l r a b == 1
def TCert.g (C : TCert) : NF Nat := fun q s l r a b => min (C.ent q s l r a b - 3) C.gm
def TCert.sa (C : TCert) (q s : Nat) : Nat :=
  if q < C.qn then tfld C.b C.ch C.st ((q * 2 + s) * 2) else 0
def TCert.sb (C : TCert) (q s : Nat) : Nat :=
  if q < C.qn then tfld C.b C.ch C.st ((q * 2 + s) * 2 + 1) else 0

def TCert.ImmAt (σ : Nat) (U : List Quint) (C : TCert) (q s l r : Nat) : Prop :=
  ∀ a, a < C.kL → ∀ b, b < C.kR → C.imm q s l r a b = true →
    (find? U q (if s = 0 then 0 else σ)).isSome = true

def TCert.ImmOk (σ : Nat) (U : List Quint) (C : TCert) : Prop :=
  ∀ q, q < C.qn → ∀ s, s < 2 → ∀ l, l < C.nL → ∀ r, r < C.nR → C.ImmAt σ U q s l r

def TCert.StartOk (C : TCert) : Prop :=
  ∀ q, q < C.qn → ∀ s, s < 2 → C.sa q s < C.kL ∧ C.sb q s < C.kR

def TCert.LiveOk (C : TCert) : Prop :=
  ∀ q, q < C.qn → ∀ s, s < 2 → ∀ l, l < C.nL → ∀ r, r < C.nR →
    C.dead q s l r (C.sa q s) (C.sb q s) = false

def TCert.Valid (σ : Nat) (U : List Quint) (C : TCert) : Prop :=
  Deterministic U ∧ (∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ)) ∧
  GAutOk C.nL C.kL C.δL C.PL C.IL C.wL C.wm ∧
  GAutOk C.nR C.kR C.δR C.PR C.IR C.wR C.wm ∧
  (∀ r ∈ U, GRuleOk C.nL C.nR C.kL C.kR C.δL C.PL C.IL C.wL C.δR C.PR C.IR C.wR
    C.dead C.imm C.g r) ∧
  C.ImmOk σ U ∧ C.StartOk ∧ C.LiveOk

instance (σ : Nat) (U : List Quint) (C : TCert) (q s l r : Nat) :
    Decidable (C.ImmAt σ U q s l r) := by
  unfold TCert.ImmAt
  infer_instance

instance (σ : Nat) (U : List Quint) (C : TCert) : Decidable (C.ImmOk σ U) := by
  unfold TCert.ImmOk
  infer_instance

instance (C : TCert) : Decidable C.StartOk := by
  unfold TCert.StartOk
  infer_instance

instance (C : TCert) : Decidable C.LiveOk := by
  unfold TCert.LiveOk
  infer_instance

instance (σ : Nat) (U : List Quint) (C : TCert) : Decidable (C.Valid σ U) := by
  unfold TCert.Valid
  infer_instance

theorem TCert.ent_zero {C : TCert} (q s l r a b : Nat) (hq : ¬ q < C.qn) :
    C.ent q s l r a b = 0 := by
  simp [TCert.ent, hq]

theorem TCert.sa_zero {C : TCert} (q s : Nat) (hq : ¬ q < C.qn) : C.sa q s = 0 := by
  simp [TCert.sa, hq]

theorem TCert.sb_zero {C : TCert} (q s : Nat) (hq : ¬ q < C.qn) : C.sb q s = 0 := by
  simp [TCert.sb, hq]

/-- **木に詰めた証明書からの判定可能性**（`decOn_pcert` と同じ議論）。 -/
theorem decOn_tcert {U : List Quint} {σ : Nat} {C : TCert} (h : C.Valid σ U) : DecOn σ U := by
  obtain ⟨_, sym, hL, hR, hrule, himm, hst, hdead⟩ := h
  refine decOn_ghost (Gm := C.gm) hL hR (fun r hr => (sym r hr).2) hrule ?_
    (fun q s l r a b => Nat.min_le_right _ _) ?_
  · intro q s l r a b hs hl hr ha hb hi
    by_cases hq : q < C.qn
    · exact himm q hq s hs l hl r hr a ha b hb hi
    · exfalso
      have e := TCert.ent_zero q s l r a b hq
      have hi' : (C.ent q s l r a b == 1) = true := hi
      rw [e] at hi'
      exact absurd hi' (by decide)
  · intro q s l r hs hl hr
    refine ⟨C.sa q s, C.sb q s, ?_, ?_, ?_⟩
    · by_cases hq : q < C.qn
      · exact (hst q hq s hs).1
      · rw [TCert.sa_zero q s hq]
        exact hL.2.1.1
    · by_cases hq : q < C.qn
      · exact (hst q hq s hs).2
      · rw [TCert.sb_zero q s hq]
        exact hR.2.1.1
    · by_cases hq : q < C.qn
      · exact hdead q hq s hs l hl r hr
      · show (C.ent q s l r (C.sa q s) (C.sb q s) == 2) = false
        rw [TCert.ent_zero q s l r _ _ hq]
        rfl

/-- **木に詰めた証明書からの非万能性。** -/
theorem no_URTMStrict_tcert {U : List Quint} {σ : Nat} {C : TCert} (h : C.Valid σ U) :
    ¬ IsUTMStrict U :=
  not_isUTMStrict_of_decOn h.1 h.2.1 (decOn_tcert h)

/-! ## 長方形ごとの検査 -/

/-- 左の要約 l・右の要約 rr の節点についての条件: すべての規則の条件、imm の節点には規則があること、
    開始の補助状態で dead でないこと。 -/
def TCert.CellOk (σ : Nat) (U : List Quint) (C : TCert) (l rr : Nat) : Prop :=
  (∀ r ∈ U, ∀ a, a < C.kL → ∀ b, b < C.kR →
    GRuleAt C.δL C.PL C.IL C.wL C.δR C.PR C.IR C.wR C.dead C.imm C.g r l rr a b) ∧
  (∀ q, q < C.qn → ∀ s, s < 2 →
    C.ImmAt σ U q s l rr ∧ C.dead q s l rr (C.sa q s) (C.sb q s) = false)

/-- 長方形 `[l0, l0 + nl) × [r0, r0 + nr)` の節点についての条件。 -/
def TCert.Box (σ : Nat) (U : List Quint) (C : TCert) (l0 nl r0 nr : Nat) : Prop :=
  ∀ i, i < nl → ∀ j, j < nr → C.CellOk σ U (l0 + i) (r0 + j)

instance (σ : Nat) (U : List Quint) (C : TCert) (l rr : Nat) : Decidable (C.CellOk σ U l rr) := by
  unfold TCert.CellOk
  infer_instance

instance (σ : Nat) (U : List Quint) (C : TCert) (l0 nl r0 nr : Nat) :
    Decidable (C.Box σ U l0 nl r0 nr) := by
  unfold TCert.Box
  infer_instance

/-- 右の要約の向きに、隣り合う長方形をつなぐ。 -/
theorem TCert.box_joinR {σ : Nat} {U : List Quint} {C : TCert} {l0 nl r0 m n : Nat}
    (h1 : C.Box σ U l0 nl r0 m) (h2 : C.Box σ U l0 nl (r0 + m) n) :
    C.Box σ U l0 nl r0 (m + n) := by
  intro i hi j hj
  by_cases hjm : j < m
  · exact h1 i hi j hjm
  · have h := h2 i hi (j - m) (by omega)
    have e : r0 + m + (j - m) = r0 + j := by omega
    rw [e] at h
    exact h

/-- 左の要約の向きに、隣り合う長方形をつなぐ。 -/
theorem TCert.box_joinL {σ : Nat} {U : List Quint} {C : TCert} {l0 m n r0 nr : Nat}
    (h1 : C.Box σ U l0 m r0 nr) (h2 : C.Box σ U (l0 + m) n r0 nr) :
    C.Box σ U l0 (m + n) r0 nr := by
  intro i hi j hj
  by_cases him : i < m
  · exact h1 i him j hj
  · have h := h2 (i - m) (by omega) j hj
    have e : l0 + m + (i - m) = l0 + i := by omega
    rw [e] at h
    exact h

/-- **長方形ごとの条件からの判定可能性。** 全体の長方形 `[0, nL) × [0, nR)` の条件と、左右のオートマトンの条件、
    開始の補助状態の条件から。 -/
theorem decOn_tcert_box {U : List Quint} {σ : Nat} {C : TCert}
    (sym : ∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ))
    (hL : GAutOk C.nL C.kL C.δL C.PL C.IL C.wL C.wm)
    (hR : GAutOk C.nR C.kR C.δR C.PR C.IR C.wR C.wm)
    (hst : C.StartOk) (hbox : C.Box σ U 0 C.nL 0 C.nR) : DecOn σ U := by
  have cell : ∀ l, l < C.nL → ∀ rr, rr < C.nR → C.CellOk σ U l rr := by
    intro l hl rr hr
    have h := hbox l hl rr hr
    simp only [Nat.zero_add] at h
    exact h
  refine decOn_ghost (Gm := C.gm) hL hR (fun r hr => (sym r hr).2)
    (fun r hr l hl rr hrr a ha b hb => (cell l hl rr hrr).1 r hr a ha b hb) ?_
    (fun q s l r a b => Nat.min_le_right _ _) ?_
  · intro q s l r a b hs hl hr ha hb hi
    by_cases hq : q < C.qn
    · exact ((cell l hl r hr).2 q hq s hs).1 a ha b hb hi
    · exfalso
      have e := TCert.ent_zero q s l r a b hq
      have hi' : (C.ent q s l r a b == 1) = true := hi
      rw [e] at hi'
      exact absurd hi' (by decide)
  · intro q s l r hs hl hr
    refine ⟨C.sa q s, C.sb q s, ?_, ?_, ?_⟩
    · by_cases hq : q < C.qn
      · exact (hst q hq s hs).1
      · rw [TCert.sa_zero q s hq]
        exact hL.2.1.1
    · by_cases hq : q < C.qn
      · exact (hst q hq s hs).2
      · rw [TCert.sb_zero q s hq]
        exact hR.2.1.1
    · by_cases hq : q < C.qn
      · exact ((cell l hl r hr).2 q hq s hs).2
      · show (C.ent q s l r (C.sa q s) (C.sb q s) == 2) = false
        rw [TCert.ent_zero q s l r _ _ hq]
        rfl

end URTM.Ghost

#print axioms URTM.Ghost.decOn_tcert_box
#print axioms URTM.Ghost.decOn_tcert
#print axioms URTM.Ghost.no_URTMStrict_tcert
