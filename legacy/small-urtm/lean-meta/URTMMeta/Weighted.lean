/-
  重みつきオートマトンの尺度と、証明書からの非万能性（T33）。**手書き**。

  表 U（記号は 0 と σ）の ID を、ヘッドの左右の半テープをそれぞれ「遠い端からヘッドへ向かって読む」決定性オートマトンで
  要約する。オートマトンの状態 0 は「ここまで全部空白」で、(0, 空白) の遷移だけが 0 へ入り、その重みは 0、ほかの遷移の
  重みは 1 以上とする。ID の節点は（状態, ヘッドの記号, 左の要約, 右の要約）。節点の集合 imm と節点の上の関数 g があって

    * imm の節点には規則があり、imm の節点の 1 歩先は imm
    * 1 歩先が imm でなければ、Φ = 左の重みの和 + 右の重みの和 + g は増えない

  なら、U の停止は 2 記号の ID の上で判定できる。imm に入れば止まらない。入らない間は Φ が初めの値以下で、重みが
  「最後の非空白までの長さ」以上なので、平行移動と端の空白を除いた ID は有限個しかない。同じ ID に戻れば止まらない。

    * `step_ok`              : 1 歩での imm の閉性と Φ の単調性
    * `not_halts_of_loop`    : 端の空白を除いて同じ ID に戻る実行は止まらない
    * `halts_iff_bound`      : 止まる ⟺ 表・ID・証明書の定数（重みと g の上界）から計算できる歩数のうちに止まる
    * `decOn_weighted`       : したがって 2 記号の ID の上で停止が判定できる
    * `not_isUTMStrict_of_decOn` : 2 記号の ID の上で停止が判定できる決定的な表は `IsUTMStrict` の意味で万能でない
    * `no_URTMStrict_wcert`  : 仮定を有限の表（`Cert`）で与えた形。`Cert.Valid` は決定可能で、具体的な機械では
      カーネルの評価（`decide +kernel`）で確かめられる

  `Refine.lean` の細分（表の状態に覚えさせる）と違い、要約はヘッドから離れたセルにも依存するので、表の細分にはならない。
  状態数・可逆性は問わない。範囲: 一般定理は表についての全称。どの機械に証明書があるかは計算で、Lean の主張ではない。
  仮定が空虚でないことの例は `WeightedExamples.lean`。
-/
import URTMMeta.Refine

namespace URTM.Weighted
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine

/-! ## 1. 半テープの要約・重み・符号 -/

/-- 記号を「空白か」に直す。 -/
def bit (a : Nat) : Nat := if a = 0 then 0 else 1

theorem bit_lt (a : Nat) : bit a < 2 := by unfold bit; split <;> omega

/-- 半テープ（ヘッドに近いセルが先頭）の要約。遠い端から読む。 -/
def sm (δ : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: l => δ (sm δ l) (bit a)

/-- 半テープの重み（読んだ遷移の重みの和）。 -/
def wt (δ w : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: l => wt δ w l + w (sm δ l) (bit a)

/-- 半テープを 2 進数に直したもの。端の空白は値を変えない。 -/
def code : List Nat → Nat
  | [] => 0
  | a :: l => bit a + 2 * code l

/-- 要約のオートマトンの条件: 状態は n 未満、(0, 空白) だけが 0 へ入り重み 0、ほかの遷移は重み 1 以上 Wm 以下。 -/
def AutOk (n : Nat) (δ w : Nat → Nat → Nat) (Wm : Nat) : Prop :=
  0 < n ∧ δ 0 0 = 0 ∧ w 0 0 = 0 ∧
    ∀ l, l < n → ∀ a, a < 2 →
      δ l a < n ∧ w l a ≤ Wm ∧ ((l ≠ 0 ∨ a ≠ 0) → δ l a ≠ 0 ∧ 1 ≤ w l a)

section Aut
variable {n Wm : Nat} {δ w : Nat → Nat → Nat}

theorem sm_lt (h : AutOk n δ w Wm) : ∀ l : List Nat, sm δ l < n
  | [] => h.1
  | a :: l => (h.2.2.2 _ (sm_lt h l) _ (bit_lt a)).1

theorem sm_tail (h : AutOk n δ w Wm) (l : List Nat) :
    δ (sm δ l.tail) (bit (l.headD 0)) = sm δ l := by
  cases l with
  | nil => simpa [sm, bit] using h.2.1
  | cons a l => rfl

theorem wt_tail (h : AutOk n δ w Wm) (l : List Nat) :
    wt δ w l.tail + w (sm δ l.tail) (bit (l.headD 0)) = wt δ w l := by
  cases l with
  | nil => simpa [wt, sm, bit] using h.2.2.1
  | cons a l => rfl

theorem code_eq_zero_of_sm (h : AutOk n δ w Wm) : ∀ l : List Nat, sm δ l = 0 → code l = 0
  | [], _ => rfl
  | a :: l, hs => by
    have key := (h.2.2.2 _ (sm_lt h l) _ (bit_lt a)).2.2
    by_cases hc : sm δ l ≠ 0 ∨ bit a ≠ 0
    · exact absurd hs (key hc).1
    · have h1 : sm δ l = 0 := by
        by_contra h'
        exact hc (Or.inl h')
      have h2 : bit a = 0 := by
        by_contra h'
        exact hc (Or.inr h')
      have h3 := code_eq_zero_of_sm h l h1
      show bit a + 2 * code l = 0
      omega

/-- 符号は重みの 2 のべき未満: 重みは「最後の非空白までの長さ」以上。 -/
theorem code_lt (h : AutOk n δ w Wm) : ∀ l : List Nat, code l < 2 ^ wt δ w l
  | [] => Nat.two_pow_pos _
  | a :: l => by
    have ih := code_lt h l
    have hb := bit_lt a
    have key := (h.2.2.2 _ (sm_lt h l) _ hb).2.2
    show bit a + 2 * code l < 2 ^ (wt δ w l + w (sm δ l) (bit a))
    by_cases hc : sm δ l ≠ 0 ∨ bit a ≠ 0
    · have hw := (key hc).2
      have h1 : 2 ^ (wt δ w l + 1) ≤ 2 ^ (wt δ w l + w (sm δ l) (bit a)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (wt δ w l + 1) = 2 * 2 ^ wt δ w l := by ring
      omega
    · have h1 : sm δ l = 0 := by
        by_contra h'
        exact hc (Or.inl h')
      have h2 : bit a = 0 := by
        by_contra h'
        exact hc (Or.inr h')
      have h3 := code_eq_zero_of_sm h l h1
      have h4 := Nat.two_pow_pos (wt δ w l + w (sm δ l) (bit a))
      omega

theorem wt_le (h : AutOk n δ w Wm) : ∀ l : List Nat, wt δ w l ≤ Wm * l.length
  | [] => Nat.zero_le _
  | a :: l => by
    have ih := wt_le h l
    have hw := (h.2.2.2 _ (sm_lt h l) _ (bit_lt a)).2.1
    have e : Wm * (l.length + 1) = Wm * l.length + Wm := by ring
    show wt δ w l + w (sm δ l) (bit a) ≤ Wm * (l.length + 1)
    omega

end Aut

theorem code_tail (l : List Nat) : code l.tail = code l / 2 := by
  cases l with
  | nil => rfl
  | cons a l =>
    have := bit_lt a
    show code l = (bit a + 2 * code l) / 2
    omega

theorem code_head (l : List Nat) : bit (l.headD 0) = code l % 2 := by
  cases l with
  | nil => rfl
  | cons a l =>
    have := bit_lt a
    show bit a = (bit a + 2 * code l) % 2
    omega

theorem code_lt' {n Wm : Nat} {δ w : Nat → Nat → Nat} (h : AutOk n δ w Wm) (l : List Nat) :
    code l < 2 ^ (wt δ w l.tail + 1) := by
  have h1 := code_lt h l.tail
  have h2 := code_tail l
  have h3 : 2 ^ (wt δ w l.tail + 1) = 2 * 2 ^ wt δ w l.tail := by ring
  omega

/-- 2 記号の列では、先頭の記号は符号で決まる。 -/
theorem head_of_code {σ : Nat} {l : List Nat} (h : l.headD 0 = 0 ∨ l.headD 0 = σ) :
    l.headD 0 = if code l % 2 = 0 then 0 else σ := by
  rw [← code_head]
  rcases h with h | h
  · rw [h]; simp [bit]
  · rw [h]
    by_cases hs : σ = 0 <;> simp [bit, hs]

/-! ## 2. 端の空白を除いた ID と、その上の 1 歩 -/

/-- ID の鍵: 状態と左右の符号。端の空白と平行移動を除いた ID を表す。 -/
def key (z : ZID) : Nat × Nat × Nat := (z.1, code z.2.1, code z.2.2)

/-- 鍵の上の動き。 -/
def kmv (o : Nat × Nat × Nat) (k : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if o.2.1 = 0 then (o.2.2, k.2.1 / 2, k.2.1 % 2 + 2 * (bit o.1 + 2 * (k.2.2 / 2)))
  else if o.2.1 = 1 then (o.2.2, k.2.1, bit o.1 + 2 * (k.2.2 / 2))
  else (o.2.2, bit o.1 + 2 * k.2.1, k.2.2 / 2)

theorem key_mv (o : Nat × Nat × Nat) (z : ZID) : key (mv o z) = kmv o (key z) := by
  obtain ⟨st, L, R⟩ := z
  unfold mv kmv
  by_cases h0 : o.2.1 = 0
  · rw [if_pos h0, if_pos h0]
    show (o.2.2, code L.tail, bit (L.headD 0) + 2 * (bit o.1 + 2 * code R.tail)) =
      (o.2.2, code L / 2, code L % 2 + 2 * (bit o.1 + 2 * (code R / 2)))
    rw [code_tail, code_tail, code_head]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : o.2.1 = 1
    · rw [if_pos h1, if_pos h1]
      show (o.2.2, code L, bit o.1 + 2 * code R.tail) = (o.2.2, code L, bit o.1 + 2 * (code R / 2))
      rw [code_tail]
    · rw [if_neg h1, if_neg h1]
      show (o.2.2, bit o.1 + 2 * code L, code R.tail) = (o.2.2, bit o.1 + 2 * code L, code R / 2)
      rw [code_tail]

/-- 鍵が同じ 2 記号の ID は、1 歩後も鍵が同じ（止まるなら両方止まる）。 -/
theorem zstep_key {U : List Quint} {σ : Nat} {z z' : ZID} (hz : Sym2 σ z) (hz' : Sym2 σ z')
    (hk : key z = key z') : (zstep U z).map key = (zstep U z').map key := by
  have hst : z.1 = z'.1 := congrArg (fun k : Nat × Nat × Nat => k.1) hk
  have hR : code z.2.2 = code z'.2.2 := congrArg (fun k : Nat × Nat × Nat => k.2.2) hk
  have hh : z.2.2.headD 0 = z'.2.2.headD 0 := by
    rw [head_of_code (sym2_head hz), head_of_code (sym2_head hz'), hR]
  rw [zstep_eq, zstep_eq, hst, hh, Option.map_map, Option.map_map]
  cases find? U z'.1 (z'.2.2.headD 0) with
  | none => rfl
  | some r =>
    show some (key (mv (rhs r) z)) = some (key (mv (rhs r) z'))
    rw [key_mv, key_mv, hk]

theorem zrun_key {U : List Quint} {σ : Nat} (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ) :
    ∀ n (z z' : ZID), Sym2 σ z → Sym2 σ z' → key z = key z' →
      (zrun U n z = none ↔ zrun U n z' = none) := by
  intro n
  induction n with
  | zero => intro z z' _ _ _; simp [zrun]
  | succ n ih =>
    intro z z' hz hz' hk
    have hm := zstep_key (U := U) hz hz' hk
    simp only [zrun]
    cases h : zstep U z with
    | none =>
      cases h' : zstep U z' with
      | none => exact Iff.rfl
      | some w' => rw [h, h'] at hm; simp at hm
    | some w =>
      cases h' : zstep U z' with
      | none => rw [h, h'] at hm; simp at hm
      | some w' =>
        rw [h, h'] at hm
        simp only [Option.map_some, Option.some.injEq] at hm
        exact ih w w' (zstep_sym2 ht hz h) (zstep_sym2 ht hz' h') hm

theorem zrun_none_mono {U : List Quint} {n : Nat} {z : ZID} (h : zrun U n z = none) (m : Nat) :
    zrun U (n + m) z = none := by
  rw [zrun_add, h]; rfl

/-- n + 1 歩走れたなら、n 歩走って、もう 1 歩進んでいる。 -/
theorem zrun_succ_some {U : List Quint} {n : Nat} {z w : ZID} (h : zrun U (n + 1) z = some w) :
    ∃ w0, zrun U n z = some w0 ∧ zstep U w0 = some w := by
  have h1 := zrun_add U n 1 z
  rw [h] at h1
  cases hn : zrun U n z with
  | none => rw [hn] at h1; simp at h1
  | some w0 =>
    rw [hn] at h1
    have h2 : zrun U 1 w0 = some w := h1.symm
    refine ⟨w0, rfl, ?_⟩
    cases hz : zstep U w0 with
    | none => simp [zrun, hz] at h2
    | some w1 =>
      simp [zrun, hz] at h2
      rw [h2]

/-- **同じ鍵に戻る実行は止まらない。** -/
theorem not_halts_of_loop {U : List Quint} {σ : Nat} (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ) {m : Nat}
    {w w' : ZID} (hw : Sym2 σ w) (hm : 0 < m) (hrun : zrun U m w = some w') (hk : key w = key w') :
    ¬ ZHalts U w := by
  have hw' : Sym2 σ w' := zrun_sym2 ht m w w' hw hrun
  have never : ∀ n, zrun U n w ≠ none := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih hn
    have hlt : m < n := by
      by_contra hle
      have hle' : n ≤ m := Nat.le_of_not_lt hle
      have h0 := zrun_none_mono hn (m - n)
      rw [Nat.add_sub_of_le hle', hrun] at h0
      simp at h0
    have h1 := zrun_add U m (n - m) w
    rw [Nat.add_sub_of_le (Nat.le_of_lt hlt), hn, hrun] at h1
    have h2 : zrun U (n - m) w' = none := h1.symm
    exact ih (n - m) (by omega) ((zrun_key ht (n - m) w w' hw hw' hk).mpr h2)
  rintro ⟨n, hn⟩
  exact never n hn

/-! ## 3. 節点とポテンシャル -/

/-- ID の節点（状態, ヘッドの記号, 左の要約, 右の要約）での値。 -/
def nd {α : Type} (δL δR : Nat → Nat → Nat) (f : Nat → Nat → Nat → Nat → α) (z : ZID) : α :=
  f z.1 (bit (z.2.2.headD 0)) (sm δL z.2.1) (sm δR z.2.2.tail)

/-- ポテンシャル Φ: 左右の重みの和 + 節点の値。 -/
def pot (δL wL δR wR : Nat → Nat → Nat) (g : Nat → Nat → Nat → Nat → Nat) (z : ZID) : Nat :=
  wt δL wL z.2.1 + wt δR wR z.2.2.tail + nd δL δR g z

/-- とどまる規則の条件（左の要約 l、右の要約 rr）。 -/
def RuleZ (imm : Nat → Nat → Nat → Nat → Bool) (g : Nat → Nat → Nat → Nat → Nat) (r : Quint)
    (l rr : Nat) : Prop :=
  (imm r.p (bit r.s) l rr = true → imm r.q (bit r.t) l rr = true) ∧
    (imm r.q (bit r.t) l rr = true ∨ g r.q (bit r.t) l rr ≤ g r.p (bit r.s) l rr)

/-- 右へ動く規則の条件。右の半テープは最寄りのセルを失うので、要約が rr になるすべての（1 つ前の要約 r'、記号 s'）を見る。 -/
def RuleR (nR : Nat) (δL wL δR wR : Nat → Nat → Nat) (imm : Nat → Nat → Nat → Nat → Bool)
    (g : Nat → Nat → Nat → Nat → Nat) (r : Quint) (l rr : Nat) : Prop :=
  ∀ r', r' < nR → ∀ s', s' < 2 → δR r' s' = rr →
    (imm r.p (bit r.s) l rr = true → imm r.q s' (δL l (bit r.t)) r' = true) ∧
      (imm r.q s' (δL l (bit r.t)) r' = true ∨
        g r.q s' (δL l (bit r.t)) r' + wL l (bit r.t) ≤ g r.p (bit r.s) l rr + wR r' s')

/-- 左へ動く規則の条件（右の鏡像）。 -/
def RuleL (nL : Nat) (δL wL δR wR : Nat → Nat → Nat) (imm : Nat → Nat → Nat → Nat → Bool)
    (g : Nat → Nat → Nat → Nat → Nat) (r : Quint) (l rr : Nat) : Prop :=
  ∀ l', l' < nL → ∀ s', s' < 2 → δL l' s' = l →
    (imm r.p (bit r.s) l rr = true → imm r.q s' l' (δR rr (bit r.t)) = true) ∧
      (imm r.q s' l' (δR rr (bit r.t)) = true ∨
        g r.q s' l' (δR rr (bit r.t)) + wR rr (bit r.t) ≤ g r.p (bit r.s) l rr + wL l' s')

/-- 規則 1 本についての条件。左の要約 l・右の要約 rr のすべてについて、1 歩先の節点へ imm が伝わり、行き先が imm で
    なければ Φ が増えない。 -/
def RuleOk (nL nR : Nat) (δL wL δR wR : Nat → Nat → Nat) (imm : Nat → Nat → Nat → Nat → Bool)
    (g : Nat → Nat → Nat → Nat → Nat) (r : Quint) : Prop :=
  ∀ l, l < nL → ∀ rr, rr < nR →
    (r.d = Dir.Z → RuleZ imm g r l rr) ∧ (r.d = Dir.R → RuleR nR δL wL δR wR imm g r l rr) ∧
      (r.d = Dir.L → RuleL nL δL wL δR wR imm g r l rr)

section Main
variable {U : List Quint} {σ nL nR Wm Gm : Nat} {δL wL δR wR : Nat → Nat → Nat}
  {imm : Nat → Nat → Nat → Nat → Bool} {g : Nat → Nat → Nat → Nat → Nat}

/-- **1 歩**: imm は次の節点へ伝わり、次の節点が imm でなければ Φ は増えない。 -/
theorem step_ok (hL : AutOk nL δL wL Wm) (hR : AutOk nR δR wR Wm)
    (hrule : ∀ r ∈ U, RuleOk nL nR δL wL δR wR imm g r) {z z' : ZID} (h : zstep U z = some z') :
    (nd δL δR imm z = true → nd δL δR imm z' = true) ∧
      (nd δL δR imm z' = true ∨ pot δL wL δR wR g z' ≤ pot δL wL δR wR g z) := by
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
    have ok := hrule r hm (sm δL L) (sm_lt hL L) (sm δR R.tail) (sm_lt hR R.tail)
    cases hd : r.d with
    | Z =>
      rw [mv_Z hd]
      have c := ok.1 hd
      unfold RuleZ at c
      rw [hp', hs'] at c
      refine ⟨c.1, ?_⟩
      rcases c.2 with c2 | c2
      · exact Or.inl c2
      · right
        show wt δL wL L + wt δR wR R.tail + g r.q (bit r.t) (sm δL L) (sm δR R.tail) ≤
          wt δL wL L + wt δR wR R.tail + g st (bit (R.headD 0)) (sm δL L) (sm δR R.tail)
        omega
    | R =>
      rw [mv_R hd]
      have c := ok.2.1 hd (sm δR R.tail.tail) (sm_lt hR _) (bit (R.tail.headD 0)) (bit_lt _)
        (sm_tail hR R.tail)
      rw [hp', hs'] at c
      refine ⟨c.1, ?_⟩
      rcases c.2 with c2 | c2
      · exact Or.inl c2
      · right
        have e := wt_tail hR R.tail
        show wt δL wL L + wL (sm δL L) (bit r.t) + wt δR wR R.tail.tail +
            g r.q (bit (R.tail.headD 0)) (δL (sm δL L) (bit r.t)) (sm δR R.tail.tail) ≤
          wt δL wL L + wt δR wR R.tail + g st (bit (R.headD 0)) (sm δL L) (sm δR R.tail)
        omega
    | L =>
      rw [mv_L hd]
      have c := ok.2.2 hd (sm δL L.tail) (sm_lt hL _) (bit (L.headD 0)) (bit_lt _) (sm_tail hL L)
      rw [hp', hs'] at c
      refine ⟨c.1, ?_⟩
      rcases c.2 with c2 | c2
      · exact Or.inl c2
      · right
        have e := wt_tail hL L
        show wt δL wL L.tail + (wt δR wR R.tail + wR (sm δR R.tail) (bit r.t)) +
            g r.q (bit (L.headD 0)) (sm δL L.tail) (δR (sm δR R.tail) (bit r.t)) ≤
          wt δL wL L + wt δR wR R.tail + g st (bit (R.headD 0)) (sm δL L) (sm δR R.tail)
        omega

/-- imm の節点にいる 2 記号の ID は止まらない。 -/
theorem imm_not_halts (hL : AutOk nL δL wL Wm) (hR : AutOk nR δR wR Wm)
    (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ)
    (hrule : ∀ r ∈ U, RuleOk nL nR δL wL δR wR imm g r)
    (himm : ∀ q s l r, s < 2 → l < nL → r < nR → imm q s l r = true →
      (find? U q (if s = 0 then 0 else σ)).isSome = true) :
    ∀ n (z : ZID), Sym2 σ z → nd δL δR imm z = true → zrun U n z ≠ none := by
  intro n
  induction n with
  | zero => intro z _ _; simp [zrun]
  | succ n ih =>
    intro z hz hi
    have hsome := himm z.1 (bit (z.2.2.headD 0)) (sm δL z.2.1) (sm δR z.2.2.tail) (bit_lt _)
      (sm_lt hL _) (sm_lt hR _) hi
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
      exact ih z' (zstep_sym2 ht hz hstep) ((step_ok hL hR hrule hstep).1 hi)

/-- imm でない節点に着いたなら、Φ は初めの値以下。 -/
theorem pot_le (hL : AutOk nL δL wL Wm) (hR : AutOk nR δR wR Wm)
    (hrule : ∀ r ∈ U, RuleOk nL nR δL wL δR wR imm g r) :
    ∀ n (z w : ZID), zrun U n z = some w → nd δL δR imm w = false →
      pot δL wL δR wR g w ≤ pot δL wL δR wR g z := by
  intro n
  induction n with
  | zero =>
    intro z w h _
    simp only [zrun, Option.some.injEq] at h
    subst h
    exact Nat.le_refl _
  | succ n ih =>
    intro z w h hni
    obtain ⟨w0, hn, hs⟩ := zrun_succ_some h
    have st := step_ok hL hR hrule hs
    have hni0 : nd δL δR imm w0 = false := by
      cases hb : nd δL δR imm w0 with
      | false => rfl
      | true =>
        rw [st.1 hb] at hni
        exact Bool.noConfusion hni
    have h0 := ih z w0 hn hni0
    rcases st.2 with c | c
    · rw [c] at hni
      exact Bool.noConfusion hni
    · exact Nat.le_trans c h0

end Main

/-! ## 4. 歩数の上界と判定 -/

/-- 規則の行き先の状態の最大値。 -/
def stB : List Quint → Nat
  | [] => 0
  | r :: U => max r.q (stB U)

theorem q_le_stB : ∀ {U : List Quint} {r : Quint}, r ∈ U → r.q ≤ stB U
  | [], _, h => by cases h
  | x :: U, r, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (q_le_stB h) (Nat.le_max_right _ _)

theorem state_le {U : List Quint} (n : Nat) (z w : ZID) (h : zrun U n z = some w) :
    w.1 ≤ z.1 + stB U := by
  cases n with
  | zero =>
    simp only [zrun, Option.some.injEq] at h
    subst h
    omega
  | succ n =>
    obtain ⟨w0, _, hs⟩ := zrun_succ_some h
    obtain ⟨r, hr, _, hq⟩ := zstep_st hs
    have := q_le_stB hr
    omega

/-- Φ の初めの値の上界（表の定数と ID の長さから計算できる）。 -/
def wB (Wm Gm : Nat) (z : ZID) : Nat := Wm * z.2.1.length + Wm * z.2.2.length + Gm

/-- 判定に回す歩数: 鍵の数。 -/
def wBound (S Wm Gm : Nat) (z : ZID) : Nat :=
  (z.1 + S + 1) * (2 ^ (wB Wm Gm z + 1) * 2 ^ (wB Wm Gm z + 1))

def wDecide (S Wm Gm : Nat) (U : List Quint) (z : ZID) : Bool :=
  (zrun U (wBound S Wm Gm z) z).isNone

theorem wBound_primrec (S Wm Gm : Nat) : Primrec (wBound S Wm Gm) := by
  have zL := (Primrec.fst.comp Primrec.snd : Primrec fun z : ZID => z.2.1)
  have zR := (Primrec.snd.comp Primrec.snd : Primrec fun z : ZID => z.2.2)
  have hB : Primrec fun z : ZID => wB Wm Gm z + 1 :=
    (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const Wm) (Primrec.list_length.comp zL))
        (Primrec.nat_mul.comp (Primrec.const Wm) (Primrec.list_length.comp zR)))
      (Primrec.const Gm)) (Primrec.const 1)).of_eq fun _ => rfl
  have hp : Primrec fun z : ZID => 2 ^ (wB Wm Gm z + 1) := pow_primrec.comp (Primrec.const 2) hB
  have h1 : Primrec fun z : ZID => z.1 + S + 1 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const S)) (Primrec.const 1)
  exact (Primrec.nat_mul.comp h1 (Primrec.nat_mul.comp hp hp)).of_eq fun _ => rfl

theorem wDecide_primrec (S Wm Gm : Nat) (U : List Quint) : Primrec (wDecide S Wm Gm U) := by
  have hr : Primrec fun z : ZID => zrun U (wBound S Wm Gm z) z :=
    zrun_primrec_uniform.comp (Primrec.pair (Primrec.const U)
      (Primrec.pair (wBound_primrec S Wm Gm) Primrec.id))
  exact (Primrec.not.comp (Primrec.option_isSome.comp hr)).of_eq fun z => by
    unfold wDecide
    cases zrun U (wBound S Wm Gm z) z <;> rfl

/-- 実行の i 歩目の鍵（止まっていれば初めの ID の鍵）。 -/
def keyAt (U : List Quint) (z : ZID) (i : Nat) : Nat × Nat × Nat := key ((zrun U i z).getD z)

theorem keyAt_eq {U : List Quint} {z w : ZID} {i : Nat} (h : zrun U i z = some w) :
    keyAt U z i = key w := by
  unfold keyAt
  rw [h]
  rfl

section Decide
variable {U : List Quint} {σ nL nR Wm Gm : Nat} {δL wL δR wR : Nat → Nat → Nat}
  {imm : Nat → Nat → Nat → Nat → Bool} {g : Nat → Nat → Nat → Nat → Nat}

theorem pot_le_wB (hL : AutOk nL δL wL Wm) (hR : AutOk nR δR wR Wm)
    (hg : ∀ q s l r, g q s l r ≤ Gm) (z : ZID) : pot δL wL δR wR g z ≤ wB Wm Gm z := by
  have h1 := wt_le hL z.2.1
  have h2 := wt_le hR z.2.2.tail
  have h3 : z.2.2.tail.length ≤ z.2.2.length := by
    rw [List.length_tail]
    omega
  have h4 : Wm * z.2.2.tail.length ≤ Wm * z.2.2.length := Nat.mul_le_mul_left _ h3
  have h5 := hg z.1 (bit (z.2.2.headD 0)) (sm δL z.2.1) (sm δR z.2.2.tail)
  show wt δL wL z.2.1 + wt δR wR z.2.2.tail +
      g z.1 (bit (z.2.2.headD 0)) (sm δL z.2.1) (sm δR z.2.2.tail) ≤
    Wm * z.2.1.length + Wm * z.2.2.length + Gm
  omega

/-- **止まる ⟺ 計算できる歩数のうちに止まる。** -/
theorem halts_iff_bound (hL : AutOk nL δL wL Wm) (hR : AutOk nR δR wR Wm)
    (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ)
    (hrule : ∀ r ∈ U, RuleOk nL nR δL wL δR wR imm g r)
    (himm : ∀ q s l r, s < 2 → l < nL → r < nR → imm q s l r = true →
      (find? U q (if s = 0 then 0 else σ)).isSome = true)
    (hg : ∀ q s l r, g q s l r ≤ Gm) {z : ZID} (hz : Sym2 σ z) :
    ZHalts U z ↔ zrun U (wBound (stB U) Wm Gm z) z = none := by
  constructor
  swap
  · intro h
    exact ⟨_, h⟩
  intro hh
  by_contra hne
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
  have hnoimm : ∀ i w, zrun U i z = some w → nd δL δR imm w = false := by
    intro i w hw
    cases hb : nd δL δR imm w with
    | false => rfl
    | true =>
      exfalso
      have hsw : Sym2 σ w := zrun_sym2 ht i z w hz hw
      have hnh : ¬ ZHalts U w := fun ⟨n, hn⟩ => imm_not_halts hL hR ht hrule himm n w hsw hb hn
      exact hnh ((ZHalts_of_zrun hw).mp hh)
  have hmaps : ∀ i ∈ Finset.range (N + 1), keyAt U z i ∈
      Finset.range (z.1 + stB U + 1) ×ˢ (Finset.range (2 ^ (B + 1)) ×ˢ Finset.range (2 ^ (B + 1))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨w, hw⟩ := hpre i (by omega)
    have hpot := pot_le hL hR hrule i z w hw (hnoimm i w hw)
    have hpz : pot δL wL δR wR g z ≤ B := by
      rw [hB]
      exact pot_le_wB hL hR hg z
    have hst := state_le i z w hw
    have hcl := code_lt hL w.2.1
    have hcr := code_lt' hR w.2.2
    have hsum : wt δL wL w.2.1 + wt δR wR w.2.2.tail ≤ pot δL wL δR wR g w := Nat.le_add_right _ _
    have e1 : 2 ^ wt δL wL w.2.1 ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ (wt δR wR w.2.2.tail + 1) ≤ 2 ^ (B + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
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

/-- **重みつきの尺度があれば、2 記号の ID の上で停止が判定できる。** -/
theorem decOn_weighted (hL : AutOk nL δL wL Wm) (hR : AutOk nR δR wR Wm)
    (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ)
    (hrule : ∀ r ∈ U, RuleOk nL nR δL wL δR wR imm g r)
    (himm : ∀ q s l r, s < 2 → l < nL → r < nR → imm q s l r = true →
      (find? U q (if s = 0 then 0 else σ)).isSome = true)
    (hg : ∀ q s l r, g q s l r ≤ Gm) : DecOn σ U := by
  refine ⟨wDecide (stB U) Wm Gm U, (wDecide_primrec _ _ _ U).to_comp, fun z hz => ?_⟩
  rw [halts_iff_bound hL hR ht hrule himm hg hz]
  unfold wDecide
  cases zrun U (wBound (stB U) Wm Gm z) z <;> simp

end Decide

/-- **2 記号の ID の上で停止が判定できる決定的な表（記号は 0 と σ）は、`IsUTMStrict` の意味で万能でない。** -/
theorem not_isUTMStrict_of_decOn {U : List Quint} {σ : Nat} (hdet : Deterministic U)
    (sym : ∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ)) (hdec : DecOn σ U) :
    ¬ IsUTMStrict U := by
  obtain ⟨f, hf, hfe⟩ := hdec
  apply not_isUTMStrict_of_halting_decidable_on
  refine ⟨f, hf, fun z hz => ?_⟩
  have hbin : Sym2 σ z := by
    intro a ha
    obtain ⟨x, hx⟩ := exists_tape_of_mem ha
    rcases hz.2.2 x with h0 | hs
    · rw [hx] at h0
      exact Or.inl h0
    · rw [hx] at hs
      simp only [symbols] at hs
      obtain ⟨r, hr, hrs⟩ := List.mem_flatMap.mp hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
      rcases hrs with h | h
      · exact (sym r hr).1.imp (fun e => h.trans e) (fun e => h.trans e)
      · exact (sym r hr).2.imp (fun e => h.trans e) (fun e => h.trans e)
  rw [halts_toID_iff hdet 0]
  exact hfe z hbin

/-! ## 5. 有限の表で与えた証明書 -/

/-- 証明書: 左右のオートマトン（状態ごとに、空白と非空白を読んだときの行き先と重み）、重みの上界 `wm`、g の上界 `gm`、
    節点ごとの値の表（`tab[状態][ヘッドの記号][左の要約][右の要約]`。値 e が 1 なら imm。g は `min (e / 2) gm`）。
    表の外の節点の値は 0（imm でなく、g = 0）。 -/
structure Cert where
  nL : Nat
  nR : Nat
  dL : List (Nat × Nat)
  dR : List (Nat × Nat)
  vL : List (Nat × Nat)
  vR : List (Nat × Nat)
  wm : Nat
  gm : Nat
  tab : List (List (List (List Nat)))

/-- 表で与えた 2 引数の関数（第 2 引数は 0 かそれ以外）。第 1 引数が表の長さ以上なら 0。 -/
def pr (l : List (Nat × Nat)) (i a : Nat) : Nat :=
  if a = 0 then (l.getD i (0, 0)).1 else (l.getD i (0, 0)).2

def Cert.ent (C : Cert) (q s l r : Nat) : Nat :=
  (((C.tab.getD q []).getD s []).getD l []).getD r 0

def Cert.imm (C : Cert) (q s l r : Nat) : Bool := C.ent q s l r == 1

def Cert.g (C : Cert) (q s l r : Nat) : Nat := min (C.ent q s l r / 2) C.gm

/-- 証明書の検査。どの条件も有限の範囲の全称で、決定可能。 -/
def Cert.Valid (σ : Nat) (U : List Quint) (C : Cert) : Prop :=
  Deterministic U ∧ (∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ)) ∧
  AutOk C.nL (pr C.dL) (pr C.vL) C.wm ∧ AutOk C.nR (pr C.dR) (pr C.vR) C.wm ∧
  (∀ r ∈ U, RuleOk C.nL C.nR (pr C.dL) (pr C.vL) (pr C.dR) (pr C.vR) C.imm C.g r) ∧
  (∀ q, q < C.tab.length → ∀ s, s < 2 → ∀ l, l < C.nL → ∀ r, r < C.nR → C.imm q s l r = true →
    (find? U q (if s = 0 then 0 else σ)).isSome = true)

instance (n : Nat) (δ w : Nat → Nat → Nat) (Wm : Nat) : Decidable (AutOk n δ w Wm) := by
  unfold AutOk
  infer_instance

instance (imm : Nat → Nat → Nat → Nat → Bool) (g : Nat → Nat → Nat → Nat → Nat) (r : Quint)
    (l rr : Nat) : Decidable (RuleZ imm g r l rr) := by
  unfold RuleZ
  infer_instance

instance (nR : Nat) (δL wL δR wR : Nat → Nat → Nat) (imm : Nat → Nat → Nat → Nat → Bool)
    (g : Nat → Nat → Nat → Nat → Nat) (r : Quint) (l rr : Nat) :
    Decidable (RuleR nR δL wL δR wR imm g r l rr) := by
  unfold RuleR
  infer_instance

instance (nL : Nat) (δL wL δR wR : Nat → Nat → Nat) (imm : Nat → Nat → Nat → Nat → Bool)
    (g : Nat → Nat → Nat → Nat → Nat) (r : Quint) (l rr : Nat) :
    Decidable (RuleL nL δL wL δR wR imm g r l rr) := by
  unfold RuleL
  infer_instance

instance (nL nR : Nat) (δL wL δR wR : Nat → Nat → Nat) (imm : Nat → Nat → Nat → Nat → Bool)
    (g : Nat → Nat → Nat → Nat → Nat) (r : Quint) : Decidable (RuleOk nL nR δL wL δR wR imm g r) := by
  unfold RuleOk
  infer_instance

instance (σ : Nat) (U : List Quint) (C : Cert) : Decidable (C.Valid σ U) := by
  unfold Cert.Valid
  infer_instance

theorem getD_ge {α : Type} : ∀ (l : List α) (d : α) (n : Nat), l.length ≤ n → l.getD n d = d
  | [], _, _, _ => by simp
  | _ :: _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, d, n + 1, h => by
    rw [List.getD_cons_succ]
    exact getD_ge l d n (Nat.le_of_succ_le_succ h)

/-- **証明書からの非万能性**: 検査 `Cert.Valid` を通る証明書を持つ表 U（記号は 0 と σ）は、`IsUTMStrict` の意味で
    万能でない。 -/
theorem no_URTMStrict_wcert {U : List Quint} {σ : Nat} {C : Cert} (h : C.Valid σ U) :
    ¬ IsUTMStrict U := by
  obtain ⟨hdet, sym, hL, hR, hrule, himm⟩ := h
  apply not_isUTMStrict_of_decOn hdet sym
  refine decOn_weighted (Gm := C.gm) hL hR (fun r hr => (sym r hr).2) hrule ?_
    (fun q s l r => Nat.min_le_right _ _)
  intro q s l r hs hl hr hi
  by_cases hq : q < C.tab.length
  · exact himm q hq s hs l hl r hr hi
  · exfalso
    have e : C.ent q s l r = 0 := by
      unfold Cert.ent
      rw [getD_ge C.tab [] q (Nat.le_of_not_lt hq)]
      simp
    unfold Cert.imm at hi
    rw [e] at hi
    exact absurd hi (by decide)

end URTM.Weighted
