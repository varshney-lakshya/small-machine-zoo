/-
  補助オートマトンつきの重みの尺度と、証明書からの非万能性（T34）。**手書き**。

  `Weighted.lean`（T33）の一般化。半テープのセルの重みを、遠い側の要約（遠い端からヘッドへ読むオートマトン）だけでなく、
  ヘッド側から読む補助のオートマトンの状態にも依存させる。補助のオートマトンの「いまの始状態」は
  テープからは決まらないので、ID に 2 つの数（左の補助状態 a、右の補助状態 b）を添えて追跡する。1 歩ごとに、
  ヘッドが入っていく側は最寄りのセル s' を失って b ↦ P s' b、離れる側は書いた記号 t を得て a ↦ I t a。
  I t a は証明書が選ぶ状態（k 未満であればよい）で、「t を読むと a へ移る」こと P t (I t a) = a は、Φ を比べる辺でだけ求める
  （下の `Edge` の inv）。補助のオートマトンは置換でなくてよい（例: 0 を読むと 0 へ戻り 1 では動かないオートマトンは
  「ヘッドに最寄りの 1 の連」を見分ける）。節点は（状態, ヘッドの記号, 左の要約, 右の要約, a, b）。

  節点の集合 dead・imm と節点の上の関数 g があって、dead でない節点から 1 歩進むと

    * 行き先は dead でなく、imm は行き先へ伝わる
    * 行き先が imm でなければ、離れる側の補助状態は選び方の条件 P t (I t a) = a を満たし、
      Φ = 左の重みの和 + 右の重みの和 + g は増えない

  が成り立ち、imm の節点には規則があり、どの（状態, ヘッドの記号, 左右の要約）にも dead でない補助状態の組が
  あるなら、U の停止は 2 記号の ID の上で判定できる。ほかに、重みは上界 Wm 以下で、空白の続きの空白は 0・それ以外は
  1 以上、g は上界 Gm 以下、という条件が要る（正確な仮定は `decOn_ghost` の文）。補助のオートマトンの状態数が 1 のときが T33 の場合にあたる。

  T33 との違いがもう 1 つある。規則の条件は「動く先の半テープの、最寄りを除いた部分の要約 r' と最寄りの記号 s'」に
  ついての全称で書いてある（T33 は要約 rr とその前者 (r', s') の全称で、状態数の 3 乗の検査になっていた）。

    * `gstep_ok`           : 1 歩での dead・imm の閉性と Φ の単調性
    * `ghalts_iff_bound`   : 止まる ⟺ 計算できる歩数のうちに止まる（歩数の上界は T33 の `wBound` と同じ）
    * `decOn_ghost`        : 2 記号の ID の上で停止が判定できる
    * `no_URTMStrict_gcert`: 仮定を有限の表（`GCert`）で与えた形。`GCert.Valid` は決定可能

  状態数・可逆性は問わない。範囲: 一般定理は表についての全称。どの機械に証明書があるかは計算で、Lean の主張ではない。
  仮定が空虚でないことの例は `GhostExamples.lean`。
-/
import URTMMeta.Weighted

namespace URTM.Ghost
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted

/-! ## 1. 補助オートマトンつきの重み -/

/-- 半テープ（ヘッドに近いセルが先頭）の重み。セルごとに、それより遠い部分の要約 `sm δ l`、補助のオートマトンが
    そのセルを読む前の状態 n、記号で決まる重みを足す。補助のオートマトンはヘッド側から読み、状態 n から始める。 -/
def gwt (δ P : Nat → Nat → Nat) (w : Nat → Nat → Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | n, a :: l => w (sm δ l) n (bit a) + gwt δ P w (P (bit a) n) l

/-- 遠い側のオートマトンの条件: 状態は n 未満で、(0, 空白) だけが 0 へ入る。 -/
def FarOk (n : Nat) (δ : Nat → Nat → Nat) : Prop :=
  0 < n ∧ δ 0 0 = 0 ∧ ∀ l, l < n → ∀ s, s < 2 → δ l s < n ∧ ((l ≠ 0 ∨ s ≠ 0) → δ l s ≠ 0)

/-- 補助のオートマトンの条件: 状態は k 未満（遷移 `P s` も、押し込みのときの選択 `I s` も）。`P s (I s a) = a` は
    ここでは求めない（規則の条件 `Edge` の inv で、Φ を比べる節点でだけ求める）。 -/
def PermOk (k : Nat) (P I : Nat → Nat → Nat) : Prop :=
  0 < k ∧ ∀ a, a < k → ∀ s, s < 2 → P s a < k ∧ I s a < k

/-- 重み 1 つの条件: Wm 以下で、空白の続きにある空白は 0、ほかは 1 以上。 -/
def WtAt (w : Nat → Nat → Nat → Nat) (Wm l a s : Nat) : Prop :=
  w l a s ≤ Wm ∧ ((l = 0 ∧ s = 0) → w l a s = 0) ∧ ((l ≠ 0 ∨ s ≠ 0) → 1 ≤ w l a s)

/-- 重みの条件。 -/
def WtOk (n k : Nat) (w : Nat → Nat → Nat → Nat) (Wm : Nat) : Prop :=
  ∀ l, l < n → ∀ a, a < k → ∀ s, s < 2 → WtAt w Wm l a s

/-- 半テープの片側の条件。遠い側のオートマトン δ は状態が n 未満で、(0, 空白) だけが 0 へ入る。補助のオートマトンは
    状態が k 未満。重みは Wm 以下で、空白の続きにある空白は 0、ほかは 1 以上。 -/
def GAutOk (n k : Nat) (δ P I : Nat → Nat → Nat) (w : Nat → Nat → Nat → Nat) (Wm : Nat) : Prop :=
  FarOk n δ ∧ PermOk k P I ∧ WtOk n k w Wm

section Aut
variable {n k Wm : Nat} {δ P I : Nat → Nat → Nat} {w : Nat → Nat → Nat → Nat}

/-- 遠い側のオートマトンは、T33 の条件を（重みを 0 と 1 にして）満たす。要約についての補題を借りるため。 -/
theorem far_ok (h : GAutOk n k δ P I w Wm) :
    AutOk n δ (fun l s => if l = 0 ∧ s = 0 then 0 else 1) 1 := by
  refine ⟨h.1.1, h.1.2.1, by simp, fun l hl s hs =>
    ⟨(h.1.2.2 l hl s hs).1, ?_, fun hc => ⟨(h.1.2.2 l hl s hs).2 hc, ?_⟩⟩⟩
  · show (if l = 0 ∧ s = 0 then 0 else 1) ≤ 1
    split <;> omega
  · have hn : ¬ (l = 0 ∧ s = 0) := fun e => hc.elim (fun c => c e.1) (fun c => c e.2)
    exact Nat.le_of_eq (if_neg hn).symm

theorem gwt_tail (h : GAutOk n k δ P I w Wm) {a : Nat} (ha : a < k) (l : List Nat) :
    w (sm δ l.tail) a (bit (l.headD 0)) + gwt δ P w (P (bit (l.headD 0)) a) l.tail =
      gwt δ P w a l := by
  cases l with
  | nil =>
    have e := (h.2.2 0 h.1.1 a ha 0 (by omega)).2.1 ⟨rfl, rfl⟩
    simpa [gwt, sm, bit] using e
  | cons x l => rfl

/-- 符号は重みの 2 のべき未満: 重みは「最後の非空白までの長さ」以上。 -/
theorem code_lt_g (h : GAutOk n k δ P I w Wm) :
    ∀ (l : List Nat) (a : Nat), a < k → code l < 2 ^ gwt δ P w a l
  | [], _, _ => Nat.two_pow_pos _
  | x :: l, a, ha => by
    have hb := bit_lt x
    have hP := (h.2.1.2 a ha _ hb).1
    have ih := code_lt_g h l (P (bit x) a) hP
    have hw := (h.2.2 _ (sm_lt (far_ok h) l) a ha _ hb).2.2
    show bit x + 2 * code l < 2 ^ (w (sm δ l) a (bit x) + gwt δ P w (P (bit x) a) l)
    by_cases hc : sm δ l ≠ 0 ∨ bit x ≠ 0
    · have h1 := hw hc
      have h2 : 2 ^ (1 + gwt δ P w (P (bit x) a) l) ≤
          2 ^ (w (sm δ l) a (bit x) + gwt δ P w (P (bit x) a) l) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (1 + gwt δ P w (P (bit x) a) l) = 2 * 2 ^ gwt δ P w (P (bit x) a) l := by ring
      omega
    · have e1 : sm δ l = 0 := by
        by_contra h'
        exact hc (Or.inl h')
      have e2 : bit x = 0 := by
        by_contra h'
        exact hc (Or.inr h')
      have h3 := code_eq_zero_of_sm (far_ok h) l e1
      have h4 := Nat.two_pow_pos (w (sm δ l) a (bit x) + gwt δ P w (P (bit x) a) l)
      omega

theorem gwt_le (h : GAutOk n k δ P I w Wm) :
    ∀ (l : List Nat) (a : Nat), a < k → gwt δ P w a l ≤ Wm * l.length
  | [], _, _ => Nat.zero_le _
  | x :: l, a, ha => by
    have hb := bit_lt x
    have ih := gwt_le h l (P (bit x) a) (h.2.1.2 a ha _ hb).1
    have hw := (h.2.2 _ (sm_lt (far_ok h) l) a ha _ hb).1
    have e : Wm * (l.length + 1) = Wm * l.length + Wm := by ring
    show w (sm δ l) a (bit x) + gwt δ P w (P (bit x) a) l ≤ Wm * (l.length + 1)
    omega

end Aut

/-! ## 2. 節点・ポテンシャル・規則の条件 -/

/-- 節点（状態, ヘッドの記号, 左の要約, 右の要約, 左の補助状態, 右の補助状態）の上の関数の型。 -/
abbrev NF (α : Type) : Type := Nat → Nat → Nat → Nat → Nat → Nat → α

/-- ID と補助状態の組の節点での値。 -/
def gnd {α : Type} (δL δR : Nat → Nat → Nat) (f : NF α) (z : ZID) (a b : Nat) : α :=
  f z.1 (bit (z.2.2.headD 0)) (sm δL z.2.1) (sm δR z.2.2.tail) a b

/-- ポテンシャル Φ: 左右の重みの和 + 節点の値。 -/
def gpot (δL PL : Nat → Nat → Nat) (wL : Nat → Nat → Nat → Nat) (δR PR : Nat → Nat → Nat)
    (wR : Nat → Nat → Nat → Nat) (g : NF Nat) (z : ZID) (a b : Nat) : Nat :=
  gwt δL PL wL a z.2.1 + gwt δR PR wR b z.2.2.tail + gnd δL δR g z a b

/-- 節点 v から節点 u への 1 歩の条件（dv・du は dead、iv・iu は imm、gv・gu は g の値。gain は離れる側に増える重み、
    loss は入っていく側から減る重み。inv は離れる側の補助状態の選び方の条件 P t (I t a) = a）。v が dead でなければ、
    u も dead でなく、imm は伝わり、u が imm でなければ inv が成り立って Φ は増えない。 -/
def Edge (inv : Prop) (dv du iv iu : Bool) (gv gu gain loss : Nat) : Prop :=
  dv = false →
    du = false ∧ (iv = true → iu = true) ∧ (iu = true ∨ (inv ∧ gu + gain ≤ gv + loss))

/-- とどまる規則の条件（左の要約 l、右の要約 rr、補助状態 a・b）。 -/
def GRuleZ (dead imm : NF Bool) (g : NF Nat) (r : Quint) (l rr a b : Nat) : Prop :=
  Edge True (dead r.p (bit r.s) l rr a b) (dead r.q (bit r.t) l rr a b)
    (imm r.p (bit r.s) l rr a b) (imm r.q (bit r.t) l rr a b)
    (g r.p (bit r.s) l rr a b) (g r.q (bit r.t) l rr a b) 0 0

/-- 右へ動く規則の条件。l は左の要約、r' は右の半テープの最寄りを除いた部分の要約、s' は最寄りの記号。 -/
def GRuleR (δL PL IL : Nat → Nat → Nat) (wL : Nat → Nat → Nat → Nat) (δR PR : Nat → Nat → Nat)
    (wR : Nat → Nat → Nat → Nat) (dead imm : NF Bool) (g : NF Nat) (r : Quint)
    (l r' s' a b : Nat) : Prop :=
  Edge (PL (bit r.t) (IL (bit r.t) a) = a) (dead r.p (bit r.s) l (δR r' s') a b)
    (dead r.q s' (δL l (bit r.t)) r' (IL (bit r.t) a) (PR s' b))
    (imm r.p (bit r.s) l (δR r' s') a b)
    (imm r.q s' (δL l (bit r.t)) r' (IL (bit r.t) a) (PR s' b))
    (g r.p (bit r.s) l (δR r' s') a b)
    (g r.q s' (δL l (bit r.t)) r' (IL (bit r.t) a) (PR s' b))
    (wL l (IL (bit r.t) a) (bit r.t)) (wR r' b s')

/-- 左へ動く規則の条件（右の鏡像）。l' は左の半テープの最寄りを除いた部分の要約、s' は最寄りの記号、rr は右の要約。 -/
def GRuleL (δL PL : Nat → Nat → Nat) (wL : Nat → Nat → Nat → Nat) (δR PR IR : Nat → Nat → Nat)
    (wR : Nat → Nat → Nat → Nat) (dead imm : NF Bool) (g : NF Nat) (r : Quint)
    (l' s' rr a b : Nat) : Prop :=
  Edge (PR (bit r.t) (IR (bit r.t) b) = b) (dead r.p (bit r.s) (δL l' s') rr a b)
    (dead r.q s' l' (δR rr (bit r.t)) (PL s' a) (IR (bit r.t) b))
    (imm r.p (bit r.s) (δL l' s') rr a b)
    (imm r.q s' l' (δR rr (bit r.t)) (PL s' a) (IR (bit r.t) b))
    (g r.p (bit r.s) (δL l' s') rr a b)
    (g r.q s' l' (δR rr (bit r.t)) (PL s' a) (IR (bit r.t) b))
    (wR rr (IR (bit r.t) b) (bit r.t)) (wL l' a s')

/-- 規則 1 本の、左右の要約 l・rr と補助状態 a・b での条件（動く向きの側では、要約は「最寄りを除いた部分」のもの）。 -/
def GRuleAt (δL PL IL : Nat → Nat → Nat) (wL : Nat → Nat → Nat → Nat)
    (δR PR IR : Nat → Nat → Nat) (wR : Nat → Nat → Nat → Nat) (dead imm : NF Bool) (g : NF Nat)
    (r : Quint) (l rr a b : Nat) : Prop :=
  (r.d = Dir.Z → GRuleZ dead imm g r l rr a b) ∧
    (r.d = Dir.R → ∀ s', s' < 2 → GRuleR δL PL IL wL δR PR wR dead imm g r l rr s' a b) ∧
    (r.d = Dir.L → ∀ s', s' < 2 → GRuleL δL PL wL δR PR IR wR dead imm g r l s' rr a b)

/-- 規則 1 本についての条件。 -/
def GRuleOk (nL nR kL kR : Nat) (δL PL IL : Nat → Nat → Nat) (wL : Nat → Nat → Nat → Nat)
    (δR PR IR : Nat → Nat → Nat) (wR : Nat → Nat → Nat → Nat) (dead imm : NF Bool) (g : NF Nat)
    (r : Quint) : Prop :=
  ∀ l, l < nL → ∀ rr, rr < nR → ∀ a, a < kL → ∀ b, b < kR →
    GRuleAt δL PL IL wL δR PR IR wR dead imm g r l rr a b

section Main
variable {U : List Quint} {σ nL nR kL kR Wm Gm : Nat} {δL PL IL δR PR IR : Nat → Nat → Nat}
  {wL wR : Nat → Nat → Nat → Nat} {dead imm : NF Bool} {g : NF Nat}

/-- **1 歩**: dead でない節点（補助状態 a・b）から 1 歩進むと、行き先に dead でない補助状態 a'・b' があって、
    imm はそこへ伝わり、そこが imm でなければ Φ は増えない。 -/
theorem gstep_ok (hL : GAutOk nL kL δL PL IL wL Wm) (hR : GAutOk nR kR δR PR IR wR Wm)
    (hrule : ∀ r ∈ U, GRuleOk nL nR kL kR δL PL IL wL δR PR IR wR dead imm g r) {z z' : ZID}
    (h : zstep U z = some z') {a b : Nat} (ha : a < kL) (hb : b < kR)
    (hd : gnd δL δR dead z a b = false) :
    ∃ a' b', a' < kL ∧ b' < kR ∧ gnd δL δR dead z' a' b' = false ∧
      (gnd δL δR imm z a b = true → gnd δL δR imm z' a' b' = true) ∧
      (gnd δL δR imm z' a' b' = true ∨
        gpot δL PL wL δR PR wR g z' a' b' ≤ gpot δL PL wL δR PR wR g z a b) := by
  rw [zstep_eq] at h
  cases hf : find? U z.1 (z.2.2.headD 0) with
  | none => rw [hf] at h; simp at h
  | some r =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨hm, hp, hs⟩ := find?_spec hf
    subst h
    obtain ⟨st, L, R⟩ := z
    have hp' : r.p = st := hp
    have hs' : r.s = R.headD 0 := hs
    have hlL := sm_lt (far_ok hL)
    have hlR := sm_lt (far_ok hR)
    cases hdir : r.d with
    | Z =>
      rw [mv_Z hdir]
      have c := (hrule r hm (sm δL L) (hlL L) (sm δR R.tail) (hlR R.tail) a ha b hb).1 hdir
      unfold GRuleZ Edge at c
      rw [hp', hs'] at c
      obtain ⟨c1, c2, c3⟩ := c hd
      refine ⟨a, b, ha, hb, c1, c2, ?_⟩
      rcases c3 with c3 | ⟨_, c3⟩
      · exact Or.inl c3
      · right
        show gwt δL PL wL a L + gwt δR PR wR b R.tail +
            g r.q (bit r.t) (sm δL L) (sm δR R.tail) a b ≤
          gwt δL PL wL a L + gwt δR PR wR b R.tail +
            g st (bit (R.headD 0)) (sm δL L) (sm δR R.tail) a b
        omega
    | R =>
      rw [mv_R hdir]
      have hbit := bit_lt (R.tail.headD 0)
      have c := (hrule r hm (sm δL L) (hlL L) (sm δR R.tail.tail) (hlR R.tail.tail) a ha b
        hb).2.1 hdir (bit (R.tail.headD 0)) hbit
      unfold GRuleR Edge at c
      rw [sm_tail (far_ok hR) R.tail, hp', hs'] at c
      obtain ⟨c1, c2, c3⟩ := c hd
      have hI := hL.2.1.2 a ha (bit r.t) (bit_lt _)
      have hPb := (hR.2.1.2 b hb (bit (R.tail.headD 0)) hbit).1
      refine ⟨IL (bit r.t) a, PR (bit (R.tail.headD 0)) b, hI.2, hPb, c1, c2, ?_⟩
      rcases c3 with c3 | ⟨e2, c3⟩
      · exact Or.inl c3
      · right
        have e := gwt_tail hR hb R.tail
        show wL (sm δL L) (IL (bit r.t) a) (bit r.t) +
              gwt δL PL wL (PL (bit r.t) (IL (bit r.t) a)) L +
            gwt δR PR wR (PR (bit (R.tail.headD 0)) b) R.tail.tail +
            g r.q (bit (R.tail.headD 0)) (δL (sm δL L) (bit r.t)) (sm δR R.tail.tail)
              (IL (bit r.t) a) (PR (bit (R.tail.headD 0)) b) ≤
          gwt δL PL wL a L + gwt δR PR wR b R.tail +
            g st (bit (R.headD 0)) (sm δL L) (sm δR R.tail) a b
        rw [e2]
        omega
    | L =>
      rw [mv_L hdir]
      have hbit := bit_lt (L.headD 0)
      have c := (hrule r hm (sm δL L.tail) (hlL L.tail) (sm δR R.tail) (hlR R.tail) a ha b
        hb).2.2 hdir (bit (L.headD 0)) hbit
      unfold GRuleL Edge at c
      rw [sm_tail (far_ok hL) L, hp', hs'] at c
      obtain ⟨c1, c2, c3⟩ := c hd
      have hI := hR.2.1.2 b hb (bit r.t) (bit_lt _)
      have hPa := (hL.2.1.2 a ha (bit (L.headD 0)) hbit).1
      refine ⟨PL (bit (L.headD 0)) a, IR (bit r.t) b, hPa, hI.2, c1, c2, ?_⟩
      rcases c3 with c3 | ⟨e2, c3⟩
      · exact Or.inl c3
      · right
        have e := gwt_tail hL ha L
        show gwt δL PL wL (PL (bit (L.headD 0)) a) L.tail +
            (wR (sm δR R.tail) (IR (bit r.t) b) (bit r.t) +
              gwt δR PR wR (PR (bit r.t) (IR (bit r.t) b)) R.tail) +
            g r.q (bit (L.headD 0)) (sm δL L.tail) (δR (sm δR R.tail) (bit r.t))
              (PL (bit (L.headD 0)) a) (IR (bit r.t) b) ≤
          gwt δL PL wL a L + gwt δR PR wR b R.tail +
            g st (bit (R.headD 0)) (sm δL L) (sm δR R.tail) a b
        rw [e2]
        omega

/-- dead でない imm の節点にいる 2 記号の ID は止まらない。 -/
theorem gimm_not_halts (hL : GAutOk nL kL δL PL IL wL Wm) (hR : GAutOk nR kR δR PR IR wR Wm)
    (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ)
    (hrule : ∀ r ∈ U, GRuleOk nL nR kL kR δL PL IL wL δR PR IR wR dead imm g r)
    (himm : ∀ q s l r a b, s < 2 → l < nL → r < nR → a < kL → b < kR → imm q s l r a b = true →
      (find? U q (if s = 0 then 0 else σ)).isSome = true) :
    ∀ n (z : ZID) (a b : Nat), Sym2 σ z → a < kL → b < kR → gnd δL δR dead z a b = false →
      gnd δL δR imm z a b = true → zrun U n z ≠ none := by
  intro n
  induction n with
  | zero => intro z _ _ _ _ _ _ _; simp [zrun]
  | succ n ih =>
    intro z a b hz ha hb hd hi
    have hsome := himm z.1 (bit (z.2.2.headD 0)) (sm δL z.2.1) (sm δR z.2.2.tail) a b (bit_lt _)
      (sm_lt (far_ok hL) _) (sm_lt (far_ok hR) _) ha hb hi
    have hhead : (if bit (z.2.2.headD 0) = 0 then 0 else σ) = z.2.2.headD 0 := by
      rcases sym2_head hz with h | h
      · rw [h]; simp [bit]
      · rw [h]
        by_cases hs : σ = 0 <;> simp [bit, hs]
    rw [hhead] at hsome
    cases hstep : zstep U z with
    | none =>
      rw [zstep_eq] at hstep
      cases hf : find? U z.1 (z.2.2.headD 0) with
      | none => rw [hf] at hsome; simp at hsome
      | some r => rw [hf] at hstep; simp at hstep
    | some z' =>
      simp only [zrun, hstep]
      obtain ⟨a', b', ha', hb', hd', hi', _⟩ := gstep_ok hL hR hrule hstep ha hb hd
      exact ih z' a' b' (zstep_sym2 ht hz hstep) ha' hb' hd' (hi' hi)

/-- dead でない補助状態から始めた実行の先には、dead でない補助状態があって、そこが imm であるか、Φ が初めの値以下。 -/
theorem gpot_le (hL : GAutOk nL kL δL PL IL wL Wm) (hR : GAutOk nR kR δR PR IR wR Wm)
    (hrule : ∀ r ∈ U, GRuleOk nL nR kL kR δL PL IL wL δR PR IR wR dead imm g r) :
    ∀ n (z w : ZID), zrun U n z = some w → ∀ a b, a < kL → b < kR →
      gnd δL δR dead z a b = false →
      ∃ a' b', a' < kL ∧ b' < kR ∧ gnd δL δR dead w a' b' = false ∧
        (gnd δL δR imm w a' b' = true ∨
          gpot δL PL wL δR PR wR g w a' b' ≤ gpot δL PL wL δR PR wR g z a b) := by
  intro n
  induction n with
  | zero =>
    intro z w h a b ha hb hd
    simp only [zrun, Option.some.injEq] at h
    subst h
    exact ⟨a, b, ha, hb, hd, Or.inr (Nat.le_refl _)⟩
  | succ n ih =>
    intro z w h a b ha hb hd
    obtain ⟨w0, hn, hs⟩ := zrun_succ_some h
    obtain ⟨a0, b0, ha0, hb0, hd0, h0⟩ := ih z w0 hn a b ha hb hd
    obtain ⟨a', b', ha', hb', hd', hi', hp'⟩ := gstep_ok hL hR hrule hs ha0 hb0 hd0
    refine ⟨a', b', ha', hb', hd', ?_⟩
    rcases hp' with c | c
    · exact Or.inl c
    · rcases h0 with c0 | c0
      · exact Or.inl (hi' c0)
      · exact Or.inr (Nat.le_trans c c0)

theorem gpot_le_wB (hL : GAutOk nL kL δL PL IL wL Wm) (hR : GAutOk nR kR δR PR IR wR Wm)
    (hg : ∀ q s l r a b, g q s l r a b ≤ Gm) (z : ZID) {a b : Nat} (ha : a < kL) (hb : b < kR) :
    gpot δL PL wL δR PR wR g z a b ≤ wB Wm Gm z := by
  have h1 := gwt_le hL z.2.1 a ha
  have h2 := gwt_le hR z.2.2.tail b hb
  have h3 : z.2.2.tail.length ≤ z.2.2.length := by
    rw [List.length_tail]
    omega
  have h4 : Wm * z.2.2.tail.length ≤ Wm * z.2.2.length := Nat.mul_le_mul_left _ h3
  have h5 := hg z.1 (bit (z.2.2.headD 0)) (sm δL z.2.1) (sm δR z.2.2.tail) a b
  show gwt δL PL wL a z.2.1 + gwt δR PR wR b z.2.2.tail +
      g z.1 (bit (z.2.2.headD 0)) (sm δL z.2.1) (sm δR z.2.2.tail) a b ≤
    Wm * z.2.1.length + Wm * z.2.2.length + Gm
  omega

/-- **止まる ⟺ 計算できる歩数のうちに止まる。** -/
theorem ghalts_iff_bound (hL : GAutOk nL kL δL PL IL wL Wm) (hR : GAutOk nR kR δR PR IR wR Wm)
    (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ)
    (hrule : ∀ r ∈ U, GRuleOk nL nR kL kR δL PL IL wL δR PR IR wR dead imm g r)
    (himm : ∀ q s l r a b, s < 2 → l < nL → r < nR → a < kL → b < kR → imm q s l r a b = true →
      (find? U q (if s = 0 then 0 else σ)).isSome = true)
    (hg : ∀ q s l r a b, g q s l r a b ≤ Gm)
    (hstart : ∀ q s l r, s < 2 → l < nL → r < nR →
      ∃ a b, a < kL ∧ b < kR ∧ dead q s l r a b = false)
    {z : ZID} (hz : Sym2 σ z) :
    ZHalts U z ↔ zrun U (wBound (stB U) Wm Gm z) z = none := by
  constructor
  swap
  · intro h
    exact ⟨_, h⟩
  intro hh
  by_contra hne
  obtain ⟨a0, b0, ha0, hb0, hd0⟩ := hstart z.1 (bit (z.2.2.headD 0)) (sm δL z.2.1)
    (sm δR z.2.2.tail) (bit_lt _) (sm_lt (far_ok hL) _) (sm_lt (far_ok hR) _)
  obtain ⟨N, hN⟩ : ∃ N, N = wBound (stB U) Wm Gm z := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = wB Wm Gm z := ⟨_, rfl⟩
  rw [← hN] at hne
  have hpre : ∀ i, i ≤ N → ∃ w, zrun U i z = some w := by
    intro i hi
    cases hi' : zrun U i z with
    | none =>
      exfalso
      apply hne
      have h0 := zrun_none_mono hi' (N - i)
      rwa [Nat.add_sub_of_le hi] at h0
    | some w => exact ⟨w, rfl⟩
  have hmaps : ∀ i ∈ Finset.range (N + 1), keyAt U z i ∈
      Finset.range (z.1 + stB U + 1) ×ˢ (Finset.range (2 ^ (B + 1)) ×ˢ Finset.range (2 ^ (B + 1))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨w, hw⟩ := hpre i (by omega)
    obtain ⟨a', b', ha', hb', hd', hor⟩ := gpot_le hL hR hrule i z w hw a0 b0 ha0 hb0 hd0
    have hpot : gpot δL PL wL δR PR wR g w a' b' ≤ gpot δL PL wL δR PR wR g z a0 b0 := by
      rcases hor with hi' | hle
      · exfalso
        have hsw : Sym2 σ w := zrun_sym2 ht i z w hz hw
        have hnh : ¬ ZHalts U w := fun ⟨n, hn⟩ =>
          gimm_not_halts hL hR ht hrule himm n w a' b' hsw ha' hb' hd' hi' hn
        exact hnh ((ZHalts_of_zrun hw).mp hh)
      · exact hle
    have hpz : gpot δL PL wL δR PR wR g z a0 b0 ≤ B := by
      rw [hB]
      exact gpot_le_wB hL hR hg z ha0 hb0
    have hst := state_le i z w hw
    have hcl := code_lt_g hL w.2.1 a' ha'
    have hcr0 := code_lt_g hR w.2.2.tail b' hb'
    have hct := code_tail w.2.2
    have hsum : gwt δL PL wL a' w.2.1 + gwt δR PR wR b' w.2.2.tail ≤
        gpot δL PL wL δR PR wR g w a' b' := Nat.le_add_right _ _
    have e1 : 2 ^ gwt δL PL wL a' w.2.1 ≤ 2 ^ (B + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ (gwt δR PR wR b' w.2.2.tail + 1) ≤ 2 ^ (B + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ (gwt δR PR wR b' w.2.2.tail + 1) = 2 * 2 ^ gwt δR PR wR b' w.2.2.tail := by ring
    have hcr : code w.2.2 < 2 ^ (gwt δR PR wR b' w.2.2.tail + 1) := by omega
    rw [keyAt_eq hw, Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range,
      Finset.mem_range]
    exact ⟨by show w.1 < z.1 + stB U + 1; omega, by show code w.2.1 < 2 ^ (B + 1); omega,
      by show code w.2.2 < 2 ^ (B + 1); omega⟩
  have hcard : (Finset.range (z.1 + stB U + 1) ×ˢ
      (Finset.range (2 ^ (B + 1)) ×ˢ Finset.range (2 ^ (B + 1)))).card <
      (Finset.range (N + 1)).card := by
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      Finset.card_range, hN, hB]
    exact Nat.lt_succ_self _
  obtain ⟨i, hi, j, hj, hij, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi hj
  have main : ∀ i j, i < j → j ≤ N → keyAt U z i = keyAt U z j → False := by
    intro i j hlt hj hfe
    obtain ⟨wi, hwi⟩ := hpre i (by omega)
    obtain ⟨wj, hwj⟩ := hpre j hj
    have hrun : zrun U (j - i) wi = some wj := by
      have h1 := zrun_add U i (j - i) z
      rw [Nat.add_sub_of_le (Nat.le_of_lt hlt), hwj, hwi] at h1
      exact h1.symm
    rw [keyAt_eq hwi, keyAt_eq hwj] at hfe
    have hswi : Sym2 σ wi := zrun_sym2 ht i z wi hz hwi
    exact not_halts_of_loop ht hswi (by omega) hrun hfe ((ZHalts_of_zrun hwi).mp hh)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact main i j h (by omega) hfe
  · exact main j i h (by omega) hfe.symm

/-- **補助オートマトンつきの重みの尺度があれば、2 記号の ID の上で停止が判定できる。** -/
theorem decOn_ghost (hL : GAutOk nL kL δL PL IL wL Wm) (hR : GAutOk nR kR δR PR IR wR Wm)
    (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ)
    (hrule : ∀ r ∈ U, GRuleOk nL nR kL kR δL PL IL wL δR PR IR wR dead imm g r)
    (himm : ∀ q s l r a b, s < 2 → l < nL → r < nR → a < kL → b < kR → imm q s l r a b = true →
      (find? U q (if s = 0 then 0 else σ)).isSome = true)
    (hg : ∀ q s l r a b, g q s l r a b ≤ Gm)
    (hstart : ∀ q s l r, s < 2 → l < nL → r < nR →
      ∃ a b, a < kL ∧ b < kR ∧ dead q s l r a b = false) : DecOn σ U := by
  refine ⟨wDecide (stB U) Wm Gm U, (wDecide_primrec _ _ _ U).to_comp, fun z hz => ?_⟩
  rw [ghalts_iff_bound hL hR ht hrule himm hg hstart hz]
  unfold wDecide
  cases zrun U (wBound (stB U) Wm Gm z) z <;> simp

end Main

/-! ## 3. 有限の表で与えた証明書 -/

/-- 証明書。`dL`・`dR` は遠い側のオートマトン（状態ごとに、空白と非空白を読んだときの行き先）。`pL`・`pR` は補助の
    オートマトン（状態ごとに、空白と非空白を読んだときの行き先）、`iL`・`iR` は押し込みのときの補助状態の選択（P t (I t a) = a は規則の条件の中で、Φ を比べる節点でだけ検査する）。`vL`・`vR` は重み
    （`v[遠い側の要約][補助状態]` が、空白と非空白の重みの組）。`st[状態][ヘッドの記号]` は初めの補助状態の組。
    `tab[状態][ヘッドの記号][左の要約][右の要約][左の補助状態][右の補助状態]` は節点の値 e で、e = 2 なら dead、
    e = 1 なら imm、g は `min (e - 3) gm`。表の外の節点の値は 0（dead でも imm でもなく、g = 0）。 -/
structure GCert where
  nL : Nat
  nR : Nat
  kL : Nat
  kR : Nat
  dL : List (Nat × Nat)
  dR : List (Nat × Nat)
  pL : List (Nat × Nat)
  iL : List (Nat × Nat)
  pR : List (Nat × Nat)
  iR : List (Nat × Nat)
  vL : List (List (Nat × Nat))
  vR : List (List (Nat × Nat))
  wm : Nat
  gm : Nat
  st : List (List (Nat × Nat))
  tab : List (List (List (List (List (List Nat)))))

/-- 表で与えた補助のオートマトンの遷移（第 1 引数が記号、第 2 引数が状態）。 -/
def prs (l : List (Nat × Nat)) (s a : Nat) : Nat := pr l a s

/-- 表で与えた重み（遠い側の要約 l、補助状態 a、記号 s）。 -/
def pw (v : List (List (Nat × Nat))) (l a s : Nat) : Nat := pr (v.getD l []) a s

def GCert.ent (C : GCert) : NF Nat := fun q s l r a b =>
  (((((C.tab.getD q []).getD s []).getD l []).getD r []).getD a []).getD b 0

def GCert.dead (C : GCert) : NF Bool := fun q s l r a b => C.ent q s l r a b == 2

def GCert.imm (C : GCert) : NF Bool := fun q s l r a b => C.ent q s l r a b == 1

def GCert.g (C : GCert) : NF Nat := fun q s l r a b => min (C.ent q s l r a b - 3) C.gm

def GCert.sa (C : GCert) (q s : Nat) : Nat := ((C.st.getD q []).getD s (0, 0)).1

def GCert.sb (C : GCert) (q s : Nat) : Nat := ((C.st.getD q []).getD s (0, 0)).2

/-- imm の節点には規則がある。 -/
def GCert.ImmAt (σ : Nat) (U : List Quint) (C : GCert) (q s l r : Nat) : Prop :=
  ∀ a, a < C.kL → ∀ b, b < C.kR → C.imm q s l r a b = true →
    (find? U q (if s = 0 then 0 else σ)).isSome = true

def GCert.ImmOk (σ : Nat) (U : List Quint) (C : GCert) : Prop :=
  ∀ q, q < C.tab.length → ∀ s, s < 2 → ∀ l, l < C.nL → ∀ r, r < C.nR → C.ImmAt σ U q s l r

/-- 初めの補助状態は範囲の中にある。 -/
def GCert.StartOk (C : GCert) : Prop :=
  ∀ q, q < C.st.length → ∀ s, s < 2 → C.sa q s < C.kL ∧ C.sb q s < C.kR

/-- 初めの補助状態を添えた節点は dead でない。 -/
def GCert.LiveOk (C : GCert) : Prop :=
  ∀ q, q < C.tab.length → ∀ s, s < 2 → ∀ l, l < C.nL → ∀ r, r < C.nR →
    C.dead q s l r (C.sa q s) (C.sb q s) = false

/-- 証明書の検査。どの条件も有限の範囲の全称で、決定可能。 -/
def GCert.Valid (σ : Nat) (U : List Quint) (C : GCert) : Prop :=
  Deterministic U ∧ (∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ)) ∧
  GAutOk C.nL C.kL (pr C.dL) (prs C.pL) (prs C.iL) (pw C.vL) C.wm ∧
  GAutOk C.nR C.kR (pr C.dR) (prs C.pR) (prs C.iR) (pw C.vR) C.wm ∧
  (∀ r ∈ U, GRuleOk C.nL C.nR C.kL C.kR (pr C.dL) (prs C.pL) (prs C.iL) (pw C.vL)
    (pr C.dR) (prs C.pR) (prs C.iR) (pw C.vR) C.dead C.imm C.g r) ∧
  C.ImmOk σ U ∧ C.StartOk ∧ C.LiveOk

instance (n : Nat) (δ : Nat → Nat → Nat) : Decidable (FarOk n δ) := by
  unfold FarOk
  infer_instance

instance (k : Nat) (P I : Nat → Nat → Nat) : Decidable (PermOk k P I) := by
  unfold PermOk
  infer_instance

instance (w : Nat → Nat → Nat → Nat) (Wm l a s : Nat) : Decidable (WtAt w Wm l a s) := by
  unfold WtAt
  infer_instance

instance (n k : Nat) (w : Nat → Nat → Nat → Nat) (Wm : Nat) : Decidable (WtOk n k w Wm) := by
  unfold WtOk
  infer_instance

instance (n k : Nat) (δ P I : Nat → Nat → Nat) (w : Nat → Nat → Nat → Nat) (Wm : Nat) :
    Decidable (GAutOk n k δ P I w Wm) := by
  unfold GAutOk
  infer_instance

instance (inv : Prop) [Decidable inv] (dv du iv iu : Bool) (gv gu gain loss : Nat) :
    Decidable (Edge inv dv du iv iu gv gu gain loss) := by
  unfold Edge
  infer_instance

instance (dead imm : NF Bool) (g : NF Nat) (r : Quint) (l rr a b : Nat) :
    Decidable (GRuleZ dead imm g r l rr a b) := by
  unfold GRuleZ
  infer_instance

instance (δL PL IL : Nat → Nat → Nat) (wL : Nat → Nat → Nat → Nat) (δR PR : Nat → Nat → Nat)
    (wR : Nat → Nat → Nat → Nat) (dead imm : NF Bool) (g : NF Nat) (r : Quint)
    (l r' s' a b : Nat) : Decidable (GRuleR δL PL IL wL δR PR wR dead imm g r l r' s' a b) := by
  unfold GRuleR
  infer_instance

instance (δL PL : Nat → Nat → Nat) (wL : Nat → Nat → Nat → Nat) (δR PR IR : Nat → Nat → Nat)
    (wR : Nat → Nat → Nat → Nat) (dead imm : NF Bool) (g : NF Nat) (r : Quint)
    (l' s' rr a b : Nat) : Decidable (GRuleL δL PL wL δR PR IR wR dead imm g r l' s' rr a b) := by
  unfold GRuleL
  infer_instance

instance (δL PL IL : Nat → Nat → Nat) (wL : Nat → Nat → Nat → Nat)
    (δR PR IR : Nat → Nat → Nat) (wR : Nat → Nat → Nat → Nat) (dead imm : NF Bool) (g : NF Nat)
    (r : Quint) (l rr a b : Nat) :
    Decidable (GRuleAt δL PL IL wL δR PR IR wR dead imm g r l rr a b) := by
  unfold GRuleAt
  infer_instance

instance (nL nR kL kR : Nat) (δL PL IL : Nat → Nat → Nat) (wL : Nat → Nat → Nat → Nat)
    (δR PR IR : Nat → Nat → Nat) (wR : Nat → Nat → Nat → Nat) (dead imm : NF Bool) (g : NF Nat)
    (r : Quint) : Decidable (GRuleOk nL nR kL kR δL PL IL wL δR PR IR wR dead imm g r) := by
  unfold GRuleOk
  infer_instance

instance (σ : Nat) (U : List Quint) (C : GCert) (q s l r : Nat) :
    Decidable (C.ImmAt σ U q s l r) := by
  unfold GCert.ImmAt
  infer_instance

instance (σ : Nat) (U : List Quint) (C : GCert) : Decidable (C.ImmOk σ U) := by
  unfold GCert.ImmOk
  infer_instance

instance (C : GCert) : Decidable C.StartOk := by
  unfold GCert.StartOk
  infer_instance

instance (C : GCert) : Decidable C.LiveOk := by
  unfold GCert.LiveOk
  infer_instance

instance (σ : Nat) (U : List Quint) (C : GCert) : Decidable (C.Valid σ U) := by
  unfold GCert.Valid
  infer_instance

/-- **証明書からの非万能性**: 検査 `GCert.Valid` を通る証明書を持つ表 U（記号は 0 と σ）は、`IsUTMStrict` の意味で
    万能でない。 -/
theorem no_URTMStrict_gcert {U : List Quint} {σ : Nat} {C : GCert} (h : C.Valid σ U) :
    ¬ IsUTMStrict U := by
  obtain ⟨hdet, sym, hL, hR, hrule, himm, hst, hdead⟩ := h
  apply not_isUTMStrict_of_decOn hdet sym
  have ent0 : ∀ q s l r a b, C.tab.length ≤ q → C.ent q s l r a b = 0 := by
    intro q s l r a b hq
    unfold GCert.ent
    rw [getD_ge C.tab [] q hq]
    simp
  refine decOn_ghost (Gm := C.gm) hL hR (fun r hr => (sym r hr).2) hrule ?_
    (fun q s l r a b => Nat.min_le_right _ _) ?_
  · intro q s l r a b hs hl hr ha hb hi
    by_cases hq : q < C.tab.length
    · exact himm q hq s hs l hl r hr a ha b hb hi
    · exfalso
      unfold GCert.imm at hi
      rw [ent0 q s l r a b (Nat.le_of_not_lt hq)] at hi
      exact absurd hi (by decide)
  · intro q s l r hs hl hr
    refine ⟨C.sa q s, C.sb q s, ?_, ?_, ?_⟩
    · by_cases hq : q < C.st.length
      · exact (hst q hq s hs).1
      · have e : C.sa q s = 0 := by
          unfold GCert.sa
          rw [getD_ge C.st [] q (Nat.le_of_not_lt hq)]
          simp
        rw [e]
        exact hL.2.1.1
    · by_cases hq : q < C.st.length
      · exact (hst q hq s hs).2
      · have e : C.sb q s = 0 := by
          unfold GCert.sb
          rw [getD_ge C.st [] q (Nat.le_of_not_lt hq)]
          simp
        rw [e]
        exact hR.2.1.1
    · by_cases hq : q < C.tab.length
      · exact hdead q hq s hs l hl r hr
      · show (C.ent q s l r (C.sa q s) (C.sb q s) == 2) = false
        rw [ent0 q s l r _ _ (Nat.le_of_not_lt hq)]
        rfl

end URTM.Ghost
