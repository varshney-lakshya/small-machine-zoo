/-
  非決定的な注釈つきの重みの尺度と、証明書からの非万能性（T35）。**手書き**。

  `Weighted.lean`（T33）・`Ghost.lean`（T34）と同じ筋（Φ が増えない → テープが有界 → 配置が有限）で、半テープの
  要約を「決定的なオートマトンの状態」から「非決定的なオートマトンの走行」に替える。

  片側のオートマトンは遷移 μ —s→ λ の集合 T と重み w を持ち、遠い端からヘッドへ読む。状態 0 は「ここまで全部空白」で、
  0 —空白→ 0 は重み 0、0 に入る遷移はこれだけ、ほかの遷移の重みは 1 以上。半テープ l（ヘッドに近いセルが先頭）の
  **注釈**は、遠い端の状態 0 から始めて l のセルを順に読む走行で、`Ann T w l λ c` は「終わりの状態が λ、重みの和が c の
  走行がある」。走行は 1 つに決まらないので、ID の節点（状態, ヘッドの記号, 左の状態 a, 右の状態 b）も 1 つに決まらない。
  証明書は、1 歩ごとに次を求める。

    * ヘッドが入っていく側は最寄りのセルを失う。その遷移（前の状態 m、記号 s'）はどれでもありうるので、全部について確かめる。
    * 離れる側は書いた記号 t のセルを得る。その遷移 a —t→ λ' は証明書が選んでよい（選び方は m・s' に依ってよい）。
    * 行き先の節点は dead でなく、imm は行き先へ伝わり、行き先が imm でなければ
      Φ = 左の重みの和 + 右の重みの和 + g は増えない。

  T33 は T が関数のグラフである場合、T34 は状態を（遠い側の要約, 補助状態）の組にした場合にあたる（どちらも
  このファイルでは証明していない。説明のための注記）。初めの注釈は、遷移を 1 つずつ選ぶ関数 ini で作る。

    * `nstep_ok`           : 1 歩での dead・imm の閉性と Φ の単調性
    * `nhalts_iff_bound`   : 止まる ⟺ 計算できる歩数のうちに止まる（歩数の上界は T33 の `wBound` と同じ）
    * `decOn_annot`        : 2 記号の ID の上で停止が判定できる
    * `no_URTMStrict_ncert`: 仮定を有限の表（`NCert`）で与えた形。`NCert.Valid` は決定可能

  状態数・可逆性は問わない。範囲: 一般定理は表についての全称。どの機械に証明書があるかは計算で、Lean の主張ではない。
  仮定が空虚でないことの例は `AnnotExamples.lean`。
-/
import URTMMeta.Ghost

namespace URTM.Annot
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted

/-! ## 1. 注釈 -/

/-- 半テープ l（ヘッドに近いセルが先頭）の注釈: 遠い端の状態 0 から l のセルを順に読み、状態 λ で終わる走行があって、
    重みの和が c。 -/
inductive Ann (T : Nat → Nat → Nat → Bool) (w : Nat → Nat → Nat → Nat) : List Nat → Nat → Nat → Prop
  | nil : Ann T w [] 0 0
  | cons {l : List Nat} {μ c : Nat} (x lam : Nat) : Ann T w l μ c → T μ (bit x) lam = true →
      Ann T w (x :: l) lam (c + w μ (bit x) lam)

/-- 遷移 1 本の条件: 0 に入るのは 0 —空白→ 0 だけ、重みは Wm 以下、0 以外に入る遷移の重みは 1 以上。 -/
def TrAt (T : Nat → Nat → Nat → Bool) (w : Nat → Nat → Nat → Nat) (Wm μ s lam : Nat) : Prop :=
  T μ s lam = true → (lam = 0 → μ = 0 ∧ s = 0) ∧ w μ s lam ≤ Wm ∧ (lam ≠ 0 → 1 ≤ w μ s lam)

/-- 片側のオートマトンの条件のうち、有限の範囲で確かめられる部分。状態は n 未満。0 —空白→ 0 は遷移で重み 0。
    0 に入る遷移は 0 —空白→ 0 だけで、0 以外に入る遷移の重みは 1 以上、どの重みも Wm 以下。ini μ s は μ から s を読む
    遷移の 1 つ。 -/
def NAutB (n : Nat) (T : Nat → Nat → Nat → Bool) (w : Nat → Nat → Nat → Nat) (ini : Nat → Nat → Nat)
    (Wm : Nat) : Prop :=
  0 < n ∧ T 0 0 0 = true ∧ w 0 0 0 = 0 ∧
  (∀ μ, μ < n → ∀ s, s < 2 → ∀ lam, lam < n → TrAt T w Wm μ s lam) ∧
  (∀ μ, μ < n → ∀ s, s < 2 → T μ s (ini μ s) = true)

/-- 片側のオートマトンの条件: 遷移は状態 n 未満の間にしか無く、`NAutB` が成り立つ。 -/
def NAutOk (n : Nat) (T : Nat → Nat → Nat → Bool) (w : Nat → Nat → Nat → Nat) (ini : Nat → Nat → Nat)
    (Wm : Nat) : Prop :=
  (∀ μ s lam, s < 2 → T μ s lam = true → μ < n ∧ lam < n) ∧ NAutB n T w ini Wm

section Aut
variable {n Wm : Nat} {T : Nat → Nat → Nat → Bool} {w : Nat → Nat → Nat → Nat} {ini : Nat → Nat → Nat}

theorem ann_lt (h : NAutOk n T w ini Wm) {l : List Nat} {lam c : Nat} (hA : Ann T w l lam c) :
    lam < n := by
  cases hA with
  | nil => exact h.2.1
  | cons x lam hA ht => exact (h.1 _ _ _ (bit_lt x) ht).2

/-- 状態 0 で終わる走行は、空白だけを読んでいて、重みは 0。 -/
theorem ann_zero (h : NAutOk n T w ini Wm) {l : List Nat} {lam c : Nat} (hA : Ann T w l lam c) :
    lam = 0 → code l = 0 ∧ c = 0 := by
  induction hA with
  | nil => intro _; exact ⟨rfl, rfl⟩
  | @cons l μ c x lam hA ht ih =>
    intro e
    have hμ := ann_lt h hA
    have hlam : lam < n := by rw [e]; exact h.2.1
    obtain ⟨e1, e2⟩ := (h.2.2.2.2.1 μ hμ (bit x) (bit_lt x) lam hlam ht).1 e
    obtain ⟨i1, i2⟩ := ih e1
    refine ⟨?_, ?_⟩
    · show bit x + 2 * code l = 0
      omega
    · rw [i2, e1, e2, e, h.2.2.2.1]

/-- 符号は重みの 2 のべき未満: 重みは「最後の非空白までの長さ」以上。 -/
theorem ann_code (h : NAutOk n T w ini Wm) {l : List Nat} {lam c : Nat} (hA : Ann T w l lam c) :
    code l < 2 ^ c := by
  induction hA with
  | nil => exact Nat.two_pow_pos _
  | @cons l μ c x lam hA ht ih =>
    have hμ := ann_lt h hA
    have hb := bit_lt x
    have hlam := (h.1 μ (bit x) lam hb ht).2
    have k := (h.2.2.2.2.1 μ hμ (bit x) hb lam hlam ht).2.2
    show bit x + 2 * code l < 2 ^ (c + w μ (bit x) lam)
    by_cases hc : lam = 0
    · have z1 := (ann_zero h (Ann.cons x lam hA ht) hc).1
      have z1' : bit x + 2 * code l = 0 := z1
      have h4 := Nat.two_pow_pos (c + w μ (bit x) lam)
      omega
    · have h1 := k hc
      have h2 : 2 ^ (c + 1) ≤ 2 ^ (c + w μ (bit x) lam) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
      omega

/-- 最寄りのセルを外す: 残りの注釈と、外したセルの遷移。空の半テープからは、空白のセル（遷移 0 —空白→ 0）が外れる。 -/
theorem ann_tail (h : NAutOk n T w ini Wm) {l : List Nat} {lam c : Nat} (hA : Ann T w l lam c) :
    ∃ μ c', Ann T w l.tail μ c' ∧ T μ (bit (l.headD 0)) lam = true ∧
      c = c' + w μ (bit (l.headD 0)) lam := by
  cases hA with
  | nil =>
    refine ⟨0, 0, Ann.nil, ?_, ?_⟩
    · have e : bit (([] : List Nat).headD 0) = 0 := rfl
      rw [e]
      exact h.2.2.1
    · have e : bit (([] : List Nat).headD 0) = 0 := rfl
      rw [e, h.2.2.2.1]
  | cons x lam hA ht => exact ⟨_, _, hA, ht, rfl⟩

/-- 初めの注釈: 遷移を ini で 1 つずつ選ぶ。 -/
theorem ann_ini (h : NAutOk n T w ini Wm) :
    ∀ l : List Nat, Ann T w l (sm ini l) (wt ini (fun μ s => w μ s (ini μ s)) l) ∧ sm ini l < n
  | [] => ⟨Ann.nil, h.2.1⟩
  | x :: l => by
    obtain ⟨ih, hlt⟩ := ann_ini h l
    have ht := h.2.2.2.2.2 (sm ini l) hlt (bit x) (bit_lt x)
    exact ⟨Ann.cons x (ini (sm ini l) (bit x)) ih ht, (h.1 _ _ _ (bit_lt x) ht).2⟩

theorem wt_ini_le (h : NAutOk n T w ini Wm) :
    ∀ l : List Nat, wt ini (fun μ s => w μ s (ini μ s)) l ≤ Wm * l.length
  | [] => Nat.zero_le _
  | x :: l => by
    have ih := wt_ini_le h l
    have hlt := (ann_ini h l).2
    have ht := h.2.2.2.2.2 (sm ini l) hlt (bit x) (bit_lt x)
    have hlam := (h.1 _ _ _ (bit_lt x) ht).2
    have hw := (h.2.2.2.2.1 _ hlt _ (bit_lt x) _ hlam ht).2.1
    have e : Wm * (l.length + 1) = Wm * l.length + Wm := by ring
    show wt ini (fun μ s => w μ s (ini μ s)) l + w (sm ini l) (bit x) (ini (sm ini l) (bit x)) ≤
      Wm * (l.length + 1)
    omega

/-- 初めに現れうる状態の集合 ok は、0 を含み、ini で閉じている。 -/
def OkCl (n : Nat) (ini : Nat → Nat → Nat) (ok : Nat → Bool) : Prop :=
  ok 0 = true ∧ ∀ μ, μ < n → ∀ s, s < 2 → ok μ = true → ok (ini μ s) = true

theorem ok_sm (h : NAutOk n T w ini Wm) {ok : Nat → Bool} (hok : OkCl n ini ok) :
    ∀ l : List Nat, ok (sm ini l) = true
  | [] => hok.1
  | x :: l => hok.2 (sm ini l) (ann_ini h l).2 (bit x) (bit_lt x) (ok_sm h hok l)

end Aut

/-! ## 2. 節点・規則の条件 -/

/-- 節点（状態, ヘッドの記号, 左の状態, 右の状態）の上の関数の型。 -/
abbrev NN (α : Type) : Type := Nat → Nat → Nat → Nat → α

/-- 節点 v から節点 u への 1 歩の条件（du は u の dead、iv・iu は imm、gv・gu は g の値。gain は離れる側に増える重み、
    loss は入っていく側から減る重み）。u は dead でなく、imm は伝わり、u が imm でなければ Φ は増えない。 -/
def NEdge (du iv iu : Bool) (gv gu gain loss : Nat) : Prop :=
  du = false ∧ (iv = true → iu = true) ∧ (iu = true ∨ gu + gain ≤ gv + loss)

/-- とどまる規則の条件（左の状態 a、右の状態 b）。 -/
def NRuleZ (dead imm : NN Bool) (g : NN Nat) (r : Quint) (a b : Nat) : Prop :=
  NEdge (dead r.q (bit r.t) a b) (imm r.p (bit r.s) a b) (imm r.q (bit r.t) a b)
    (g r.p (bit r.s) a b) (g r.q (bit r.t) a b) 0 0

/-- 右へ動く規則の条件。右の最寄りのセルの遷移が m —s'→ b なら、左に押し込む遷移 a —t→ λ' をうまく選べる。 -/
def NRuleR (nL : Nat) (TL : Nat → Nat → Nat → Bool) (wL : Nat → Nat → Nat → Nat)
    (TR : Nat → Nat → Nat → Bool) (wR : Nat → Nat → Nat → Nat) (dead imm : NN Bool) (g : NN Nat)
    (r : Quint) (a b m s' : Nat) : Prop :=
  TR m s' b = true → ∃ l2, l2 < nL ∧ (TL a (bit r.t) l2 = true ∧
    NEdge (dead r.q s' l2 m) (imm r.p (bit r.s) a b) (imm r.q s' l2 m)
      (g r.p (bit r.s) a b) (g r.q s' l2 m) (wL a (bit r.t) l2) (wR m s' b))

/-- 左へ動く規則の条件（右の鏡像）。 -/
def NRuleL (nR : Nat) (TL : Nat → Nat → Nat → Bool) (wL : Nat → Nat → Nat → Nat)
    (TR : Nat → Nat → Nat → Bool) (wR : Nat → Nat → Nat → Nat) (dead imm : NN Bool) (g : NN Nat)
    (r : Quint) (a b m s' : Nat) : Prop :=
  TL m s' a = true → ∃ l2, l2 < nR ∧ (TR b (bit r.t) l2 = true ∧
    NEdge (dead r.q s' m l2) (imm r.p (bit r.s) a b) (imm r.q s' m l2)
      (g r.p (bit r.s) a b) (g r.q s' m l2) (wR b (bit r.t) l2) (wL m s' a))

/-- 規則 1 本の、節点（左の状態 a、右の状態 b）での条件。dead の節点では何も求めない。 -/
def NRuleAt (nL nR : Nat) (TL : Nat → Nat → Nat → Bool) (wL : Nat → Nat → Nat → Nat)
    (TR : Nat → Nat → Nat → Bool) (wR : Nat → Nat → Nat → Nat) (dead imm : NN Bool) (g : NN Nat)
    (r : Quint) (a b : Nat) : Prop :=
  dead r.p (bit r.s) a b = false →
    (r.d = Dir.Z → NRuleZ dead imm g r a b) ∧
    (r.d = Dir.R → ∀ m, m < nR → ∀ s', s' < 2 → NRuleR nL TL wL TR wR dead imm g r a b m s') ∧
    (r.d = Dir.L → ∀ m, m < nL → ∀ s', s' < 2 → NRuleL nR TL wL TR wR dead imm g r a b m s')

/-- 規則 1 本についての条件。 -/
def NRuleOk (nL nR : Nat) (TL : Nat → Nat → Nat → Bool) (wL : Nat → Nat → Nat → Nat)
    (TR : Nat → Nat → Nat → Bool) (wR : Nat → Nat → Nat → Nat) (dead imm : NN Bool) (g : NN Nat)
    (r : Quint) : Prop :=
  ∀ a, a < nL → ∀ b, b < nR → NRuleAt nL nR TL wL TR wR dead imm g r a b

/-- ID の注釈: 左右の半テープの走行（終わりの状態 a・b、重みの和 cL・cR）があって、節点は dead でない。 -/
def NAt (TL : Nat → Nat → Nat → Bool) (wL : Nat → Nat → Nat → Nat) (TR : Nat → Nat → Nat → Bool)
    (wR : Nat → Nat → Nat → Nat) (dead : NN Bool) (z : ZID) (a b cL cR : Nat) : Prop :=
  Ann TL wL z.2.1 a cL ∧ Ann TR wR z.2.2.tail b cR ∧ dead z.1 (bit (z.2.2.headD 0)) a b = false

section Main
variable {U : List Quint} {σ nL nR Wm Gm : Nat} {TL TR : Nat → Nat → Nat → Bool}
  {wL wR : Nat → Nat → Nat → Nat} {iniL iniR : Nat → Nat → Nat} {dead imm : NN Bool} {g : NN Nat}

/-- **1 歩**: 注釈つきの ID から 1 歩進むと、行き先にも注釈があって、imm はそこへ伝わり、そこが imm でなければ
    Φ は増えない。 -/
theorem nstep_ok (hL : NAutOk nL TL wL iniL Wm) (hR : NAutOk nR TR wR iniR Wm)
    (hrule : ∀ r ∈ U, NRuleOk nL nR TL wL TR wR dead imm g r) {z z' : ZID}
    (h : zstep U z = some z') {a b cL cR : Nat} (hz : NAt TL wL TR wR dead z a b cL cR) :
    ∃ a' b' cL' cR', NAt TL wL TR wR dead z' a' b' cL' cR' ∧
      (imm z.1 (bit (z.2.2.headD 0)) a b = true → imm z'.1 (bit (z'.2.2.headD 0)) a' b' = true) ∧
      (imm z'.1 (bit (z'.2.2.headD 0)) a' b' = true ∨
        cL' + cR' + g z'.1 (bit (z'.2.2.headD 0)) a' b' ≤
          cL + cR + g z.1 (bit (z.2.2.headD 0)) a b) := by
  rw [zstep_eq] at h
  cases hf : find? U z.1 (z.2.2.headD 0) with
  | none => rw [hf] at h; simp at h
  | some r =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨hm, hp, hs⟩ := find?_spec hf
    subst h
    obtain ⟨st, L, R⟩ := z
    obtain ⟨hAL, hAR, hd⟩ := hz
    replace hAL : Ann TL wL L a cL := hAL
    replace hAR : Ann TR wR R.tail b cR := hAR
    replace hd : dead st (bit (R.headD 0)) a b = false := hd
    have hp' : r.p = st := hp
    have hs' : r.s = R.headD 0 := hs
    have ha := ann_lt hL hAL
    have hb := ann_lt hR hAR
    have hd' : dead r.p (bit r.s) a b = false := by rw [hp', hs']; exact hd
    have c := hrule r hm a ha b hb hd'
    cases hdir : r.d with
    | Z =>
      rw [mv_Z hdir]
      have c1 := c.1 hdir
      unfold NRuleZ NEdge at c1
      rw [hp', hs'] at c1
      obtain ⟨e1, e2, e3⟩ := c1
      refine ⟨a, b, cL, cR, ⟨hAL, hAR, e1⟩, e2, ?_⟩
      rcases e3 with e3 | e3
      · exact Or.inl e3
      · right
        show cL + cR + g r.q (bit r.t) a b ≤ cL + cR + g st (bit (R.headD 0)) a b
        omega
    | R =>
      rw [mv_R hdir]
      obtain ⟨m, c', hAt, hT, hc⟩ := ann_tail hR hAR
      have c2 := c.2.1 hdir m (ann_lt hR hAt) (bit (R.tail.headD 0)) (bit_lt _)
      unfold NRuleR NEdge at c2
      rw [hp', hs'] at c2
      obtain ⟨l2, _, hT2, e1, e2, e3⟩ := c2 hT
      refine ⟨l2, m, cL + wL a (bit r.t) l2, c', ⟨Ann.cons r.t l2 hAL hT2, hAt, e1⟩, e2, ?_⟩
      rcases e3 with e3 | e3
      · exact Or.inl e3
      · right
        show cL + wL a (bit r.t) l2 + c' + g r.q (bit (R.tail.headD 0)) l2 m ≤
          cL + cR + g st (bit (R.headD 0)) a b
        omega
    | L =>
      rw [mv_L hdir]
      obtain ⟨m, c', hAt, hT, hc⟩ := ann_tail hL hAL
      have c2 := c.2.2 hdir m (ann_lt hL hAt) (bit (L.headD 0)) (bit_lt _)
      unfold NRuleL NEdge at c2
      rw [hp', hs'] at c2
      obtain ⟨l2, _, hT2, e1, e2, e3⟩ := c2 hT
      refine ⟨m, l2, c', cR + wR b (bit r.t) l2, ⟨hAt, Ann.cons r.t l2 hAR hT2, e1⟩, e2, ?_⟩
      rcases e3 with e3 | e3
      · exact Or.inl e3
      · right
        show c' + (cR + wR b (bit r.t) l2) + g r.q (bit (L.headD 0)) m l2 ≤
          cL + cR + g st (bit (R.headD 0)) a b
        omega

/-- imm の節点の注釈を持つ 2 記号の ID は止まらない。 -/
theorem nimm_not_halts (hL : NAutOk nL TL wL iniL Wm) (hR : NAutOk nR TR wR iniR Wm)
    (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ)
    (hrule : ∀ r ∈ U, NRuleOk nL nR TL wL TR wR dead imm g r)
    (himm : ∀ q s a b, s < 2 → a < nL → b < nR → imm q s a b = true →
      (find? U q (if s = 0 then 0 else σ)).isSome = true) :
    ∀ n (z : ZID) (a b cL cR : Nat), Sym2 σ z → NAt TL wL TR wR dead z a b cL cR →
      imm z.1 (bit (z.2.2.headD 0)) a b = true → zrun U n z ≠ none := by
  intro n
  induction n with
  | zero => intro z _ _ _ _ _ _ _; simp [zrun]
  | succ n ih =>
    intro z a b cL cR hz hA hi
    have hsome := himm z.1 (bit (z.2.2.headD 0)) a b (bit_lt _) (ann_lt hL hA.1)
      (ann_lt hR hA.2.1) hi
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
      obtain ⟨a', b', cL', cR', hA', hi', _⟩ := nstep_ok hL hR hrule hstep hA
      exact ih z' a' b' cL' cR' (zstep_sym2 ht hz hstep) hA' (hi' hi)

/-- 注釈つきの ID から始めた実行の先にも注釈があって、そこが imm であるか、Φ が初めの値以下。 -/
theorem npot_le (hL : NAutOk nL TL wL iniL Wm) (hR : NAutOk nR TR wR iniR Wm)
    (hrule : ∀ r ∈ U, NRuleOk nL nR TL wL TR wR dead imm g r) :
    ∀ n (z w : ZID), zrun U n z = some w → ∀ a b cL cR, NAt TL wL TR wR dead z a b cL cR →
      ∃ a' b' cL' cR', NAt TL wL TR wR dead w a' b' cL' cR' ∧
        (imm w.1 (bit (w.2.2.headD 0)) a' b' = true ∨
          cL' + cR' + g w.1 (bit (w.2.2.headD 0)) a' b' ≤
            cL + cR + g z.1 (bit (z.2.2.headD 0)) a b) := by
  intro n
  induction n with
  | zero =>
    intro z w h a b cL cR hA
    simp only [zrun, Option.some.injEq] at h
    subst h
    exact ⟨a, b, cL, cR, hA, Or.inr (Nat.le_refl _)⟩
  | succ n ih =>
    intro z w h a b cL cR hA
    obtain ⟨w0, hn, hs⟩ := zrun_succ_some h
    obtain ⟨a0, b0, cL0, cR0, hA0, h0⟩ := ih z w0 hn a b cL cR hA
    obtain ⟨a', b', cL', cR', hA', hi', hp'⟩ := nstep_ok hL hR hrule hs hA0
    refine ⟨a', b', cL', cR', hA', ?_⟩
    rcases hp' with c | c
    · exact Or.inl c
    · rcases h0 with c0 | c0
      · exact Or.inl (hi' c0)
      · exact Or.inr (Nat.le_trans c c0)

/-- **止まる ⟺ 計算できる歩数のうちに止まる。** -/
theorem nhalts_iff_bound (hL : NAutOk nL TL wL iniL Wm) (hR : NAutOk nR TR wR iniR Wm)
    (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ)
    (hrule : ∀ r ∈ U, NRuleOk nL nR TL wL TR wR dead imm g r)
    (himm : ∀ q s a b, s < 2 → a < nL → b < nR → imm q s a b = true →
      (find? U q (if s = 0 then 0 else σ)).isSome = true)
    (hg : ∀ q s a b, g q s a b ≤ Gm) {okL okR : Nat → Bool}
    (hokL : OkCl nL iniL okL) (hokR : OkCl nR iniR okR)
    (hstart : ∀ q s a b, s < 2 → a < nL → b < nR → okL a = true → okR b = true →
      dead q s a b = false)
    {z : ZID} (hz : Sym2 σ z) :
    ZHalts U z ↔ zrun U (wBound (stB U) Wm Gm z) z = none := by
  constructor
  swap
  · intro h
    exact ⟨_, h⟩
  intro hh
  by_contra hne
  obtain ⟨hA0L, hl0⟩ := ann_ini hL z.2.1
  obtain ⟨hA0R, hr0⟩ := ann_ini hR z.2.2.tail
  have hd0 := hstart z.1 (bit (z.2.2.headD 0)) _ _ (bit_lt _) hl0 hr0 (ok_sm hL hokL z.2.1)
    (ok_sm hR hokR z.2.2.tail)
  have hA0 : NAt TL wL TR wR dead z (sm iniL z.2.1) (sm iniR z.2.2.tail)
      (wt iniL (fun μ s => wL μ s (iniL μ s)) z.2.1)
      (wt iniR (fun μ s => wR μ s (iniR μ s)) z.2.2.tail) := ⟨hA0L, hA0R, hd0⟩
  obtain ⟨N, hN⟩ : ∃ N, N = wBound (stB U) Wm Gm z := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = wB Wm Gm z := ⟨_, rfl⟩
  rw [← hN] at hne
  have hpz : wt iniL (fun μ s => wL μ s (iniL μ s)) z.2.1 +
      wt iniR (fun μ s => wR μ s (iniR μ s)) z.2.2.tail +
      g z.1 (bit (z.2.2.headD 0)) (sm iniL z.2.1) (sm iniR z.2.2.tail) ≤ B := by
    have h1 := wt_ini_le hL z.2.1
    have h2 := wt_ini_le hR z.2.2.tail
    have h3 : z.2.2.tail.length ≤ z.2.2.length := by
      rw [List.length_tail]
      omega
    have h4 : Wm * z.2.2.tail.length ≤ Wm * z.2.2.length := Nat.mul_le_mul_left _ h3
    have h5 := hg z.1 (bit (z.2.2.headD 0)) (sm iniL z.2.1) (sm iniR z.2.2.tail)
    rw [hB]
    show _ ≤ Wm * z.2.1.length + Wm * z.2.2.length + Gm
    omega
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
    obtain ⟨a', b', cL', cR', hA', hor⟩ := npot_le hL hR hrule i z w hw _ _ _ _ hA0
    have hpot : cL' + cR' + g w.1 (bit (w.2.2.headD 0)) a' b' ≤ B := by
      rcases hor with hi' | hle
      · exfalso
        have hsw : Sym2 σ w := zrun_sym2 ht i z w hz hw
        have hnh : ¬ ZHalts U w := fun ⟨n, hn⟩ =>
          nimm_not_halts hL hR ht hrule himm n w a' b' cL' cR' hsw hA' hi' hn
        exact hnh ((ZHalts_of_zrun hw).mp hh)
      · exact Nat.le_trans hle hpz
    have hst := state_le i z w hw
    have hcl := ann_code hL hA'.1
    have hcr0 := ann_code hR hA'.2.1
    have hct := code_tail w.2.2
    have e1 : 2 ^ cL' ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ (cR' + 1) ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ (cR' + 1) = 2 * 2 ^ cR' := by ring
    have hcr : code w.2.2 < 2 ^ (cR' + 1) := by omega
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

/-- **非決定的な注釈つきの重みの尺度があれば、2 記号の ID の上で停止が判定できる。** -/
theorem decOn_annot (hL : NAutOk nL TL wL iniL Wm) (hR : NAutOk nR TR wR iniR Wm)
    (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ)
    (hrule : ∀ r ∈ U, NRuleOk nL nR TL wL TR wR dead imm g r)
    (himm : ∀ q s a b, s < 2 → a < nL → b < nR → imm q s a b = true →
      (find? U q (if s = 0 then 0 else σ)).isSome = true)
    (hg : ∀ q s a b, g q s a b ≤ Gm) {okL okR : Nat → Bool}
    (hokL : OkCl nL iniL okL) (hokR : OkCl nR iniR okR)
    (hstart : ∀ q s a b, s < 2 → a < nL → b < nR → okL a = true → okR b = true →
      dead q s a b = false) : DecOn σ U := by
  refine ⟨wDecide (stB U) Wm Gm U, (wDecide_primrec _ _ _ U).to_comp, fun z hz => ?_⟩
  rw [nhalts_iff_bound hL hR ht hrule himm hg hokL hokR hstart hz]
  unfold wDecide
  cases zrun U (wBound (stB U) Wm Gm z) z <;> simp

end Main

/-! ## 3. 有限の表で与えた証明書 -/

/-- 証明書。`tL`・`tR` は遷移の表で、`t[μ][s][λ]` が 0 なら遷移なし、そうでなければ（重み + 1）。`iL`・`iR` は初めの注釈で
    選ぶ遷移の行き先（状態ごとに、空白と非空白を読んだとき）。`oL`・`oR` は初めの注釈に現れうる状態の印（0 でなければ
    現れうる）。`tab[状態][ヘッドの記号][左の状態][右の状態]` は節点の値 e で、e = 2 なら dead、e = 1 なら imm、
    g は `min (e - 3) gm`。表の外の節点の値は 0（dead でも imm でもなく、g = 0）。 -/
structure NCert where
  nL : Nat
  nR : Nat
  tL : List (List (List Nat))
  tR : List (List (List Nat))
  iL : List (Nat × Nat)
  iR : List (Nat × Nat)
  oL : List Nat
  oR : List Nat
  wm : Nat
  gm : Nat
  tab : List (List (List (List Nat)))

/-- 表で与えた遷移の値。 -/
def tv (t : List (List (List Nat))) (μ s lam : Nat) : Nat := ((t.getD μ []).getD s []).getD lam 0

def tT (t : List (List (List Nat))) (μ s lam : Nat) : Bool := tv t μ s lam != 0

def tW (t : List (List (List Nat))) (μ s lam : Nat) : Nat := tv t μ s lam - 1

def tok (o : List Nat) (a : Nat) : Bool := o.getD a 0 != 0

/-- 遷移の表の形: 行は n 本以下で、どの行き先の列も n 個以下。 -/
def TabOk (n : Nat) (t : List (List (List Nat))) : Prop :=
  t.length ≤ n ∧ ∀ μ, μ < n → ∀ s, s < 2 → ((t.getD μ []).getD s []).length ≤ n

def NCert.ent (C : NCert) : NN Nat := fun q s a b =>
  (((C.tab.getD q []).getD s []).getD a []).getD b 0

def NCert.dead (C : NCert) : NN Bool := fun q s a b => C.ent q s a b == 2

def NCert.imm (C : NCert) : NN Bool := fun q s a b => C.ent q s a b == 1

def NCert.g (C : NCert) : NN Nat := fun q s a b => min (C.ent q s a b - 3) C.gm

/-- imm の節点には規則がある。 -/
def NCert.ImmOk (σ : Nat) (U : List Quint) (C : NCert) : Prop :=
  ∀ q, q < C.tab.length → ∀ s, s < 2 → ∀ a, a < C.nL → ∀ b, b < C.nR → C.imm q s a b = true →
    (find? U q (if s = 0 then 0 else σ)).isSome = true

def NCert.LiveAt (C : NCert) (q s a b : Nat) : Prop :=
  tok C.oL a = true → tok C.oR b = true → C.dead q s a b = false

/-- 初めの注釈に現れうる状態の節点は dead でない。 -/
def NCert.LiveOk (C : NCert) : Prop :=
  ∀ q, q < C.tab.length → ∀ s, s < 2 → ∀ a, a < C.nL → ∀ b, b < C.nR → C.LiveAt q s a b

/-- 証明書の検査。どの条件も有限の範囲の全称と存在で、決定可能。 -/
def NCert.Valid (σ : Nat) (U : List Quint) (C : NCert) : Prop :=
  Deterministic U ∧ (∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ)) ∧
  TabOk C.nL C.tL ∧ TabOk C.nR C.tR ∧
  NAutB C.nL (tT C.tL) (tW C.tL) (pr C.iL) C.wm ∧ NAutB C.nR (tT C.tR) (tW C.tR) (pr C.iR) C.wm ∧
  (∀ r ∈ U, NRuleOk C.nL C.nR (tT C.tL) (tW C.tL) (tT C.tR) (tW C.tR) C.dead C.imm C.g r) ∧
  C.ImmOk σ U ∧ OkCl C.nL (pr C.iL) (tok C.oL) ∧ OkCl C.nR (pr C.iR) (tok C.oR) ∧ C.LiveOk

instance (T : Nat → Nat → Nat → Bool) (w : Nat → Nat → Nat → Nat) (Wm μ s lam : Nat) :
    Decidable (TrAt T w Wm μ s lam) := by
  unfold TrAt
  infer_instance

instance (n : Nat) (T : Nat → Nat → Nat → Bool) (w : Nat → Nat → Nat → Nat) (ini : Nat → Nat → Nat)
    (Wm : Nat) : Decidable (NAutB n T w ini Wm) := by
  unfold NAutB
  infer_instance

instance (n : Nat) (ini : Nat → Nat → Nat) (ok : Nat → Bool) : Decidable (OkCl n ini ok) := by
  unfold OkCl
  infer_instance

instance (n : Nat) (t : List (List (List Nat))) : Decidable (TabOk n t) := by
  unfold TabOk
  infer_instance

instance (du iv iu : Bool) (gv gu gain loss : Nat) : Decidable (NEdge du iv iu gv gu gain loss) := by
  unfold NEdge
  infer_instance

instance (dead imm : NN Bool) (g : NN Nat) (r : Quint) (a b : Nat) :
    Decidable (NRuleZ dead imm g r a b) := by
  unfold NRuleZ
  infer_instance

instance (nL : Nat) (TL : Nat → Nat → Nat → Bool) (wL : Nat → Nat → Nat → Nat)
    (TR : Nat → Nat → Nat → Bool) (wR : Nat → Nat → Nat → Nat) (dead imm : NN Bool) (g : NN Nat)
    (r : Quint) (a b m s' : Nat) : Decidable (NRuleR nL TL wL TR wR dead imm g r a b m s') := by
  unfold NRuleR
  infer_instance

instance (nR : Nat) (TL : Nat → Nat → Nat → Bool) (wL : Nat → Nat → Nat → Nat)
    (TR : Nat → Nat → Nat → Bool) (wR : Nat → Nat → Nat → Nat) (dead imm : NN Bool) (g : NN Nat)
    (r : Quint) (a b m s' : Nat) : Decidable (NRuleL nR TL wL TR wR dead imm g r a b m s') := by
  unfold NRuleL
  infer_instance

instance (nL nR : Nat) (TL : Nat → Nat → Nat → Bool) (wL : Nat → Nat → Nat → Nat)
    (TR : Nat → Nat → Nat → Bool) (wR : Nat → Nat → Nat → Nat) (dead imm : NN Bool) (g : NN Nat)
    (r : Quint) (a b : Nat) : Decidable (NRuleAt nL nR TL wL TR wR dead imm g r a b) := by
  unfold NRuleAt
  infer_instance

instance (nL nR : Nat) (TL : Nat → Nat → Nat → Bool) (wL : Nat → Nat → Nat → Nat)
    (TR : Nat → Nat → Nat → Bool) (wR : Nat → Nat → Nat → Nat) (dead imm : NN Bool) (g : NN Nat)
    (r : Quint) : Decidable (NRuleOk nL nR TL wL TR wR dead imm g r) := by
  unfold NRuleOk
  infer_instance

instance (σ : Nat) (U : List Quint) (C : NCert) : Decidable (C.ImmOk σ U) := by
  unfold NCert.ImmOk
  infer_instance

instance (C : NCert) (q s a b : Nat) : Decidable (C.LiveAt q s a b) := by
  unfold NCert.LiveAt
  infer_instance

instance (C : NCert) : Decidable C.LiveOk := by
  unfold NCert.LiveOk
  infer_instance

instance (σ : Nat) (U : List Quint) (C : NCert) : Decidable (C.Valid σ U) := by
  unfold NCert.Valid
  infer_instance

/-- 表の形が合っていれば、遷移は状態 n 未満の間にしか無い。 -/
theorem tT_lt {n : Nat} {t : List (List (List Nat))} (h : TabOk n t) (μ s lam : Nat) (hs : s < 2)
    (hT : tT t μ s lam = true) : μ < n ∧ lam < n := by
  have hμ : μ < n := by
    by_contra hc
    have e : t.getD μ [] = [] := getD_ge t [] μ (by have := h.1; omega)
    unfold tT tv at hT
    rw [e] at hT
    simp at hT
  refine ⟨hμ, ?_⟩
  by_contra hc
  have e : ((t.getD μ []).getD s []).getD lam 0 = 0 :=
    getD_ge _ 0 lam (by have := h.2 μ hμ s hs; omega)
  unfold tT tv at hT
  rw [e] at hT
  simp at hT

/-- **検査を通る証明書があれば、2 記号の ID の上で停止が判定できる。** -/
theorem decOn_ncert {U : List Quint} {σ : Nat} {C : NCert} (h : C.Valid σ U) : DecOn σ U := by
  obtain ⟨_, sym, hsL, hsR, hL, hR, hrule, himm, hokL, hokR, hlive⟩ := h
  have ent0 : ∀ q s a b, C.tab.length ≤ q → C.ent q s a b = 0 := by
    intro q s a b hq
    unfold NCert.ent
    rw [getD_ge C.tab [] q hq]
    simp
  refine decOn_annot (Gm := C.gm) ⟨tT_lt hsL, hL⟩ ⟨tT_lt hsR, hR⟩ (fun r hr => (sym r hr).2) hrule ?_
    (fun q s a b => Nat.min_le_right _ _) hokL hokR ?_
  · intro q s a b hs ha hb hi
    by_cases hq : q < C.tab.length
    · exact himm q hq s hs a ha b hb hi
    · exfalso
      unfold NCert.imm at hi
      rw [ent0 q s a b (Nat.le_of_not_lt hq)] at hi
      exact absurd hi (by decide)
  · intro q s a b hs ha hb hoa hob
    by_cases hq : q < C.tab.length
    · exact hlive q hq s hs a ha b hb hoa hob
    · show (C.ent q s a b == 2) = false
      rw [ent0 q s a b (Nat.le_of_not_lt hq)]
      rfl

/-- **証明書からの非万能性**: 検査 `NCert.Valid` を通る証明書を持つ表 U（記号は 0 と σ）は、`IsUTMStrict` の意味で
    万能でない。 -/
theorem no_URTMStrict_ncert {U : List Quint} {σ : Nat} {C : NCert} (h : C.Valid σ U) :
    ¬ IsUTMStrict U :=
  not_isUTMStrict_of_decOn h.1 h.2.1 (decOn_ncert h)

end URTM.Annot

#print axioms URTM.Annot.nstep_ok
#print axioms URTM.Annot.nhalts_iff_bound
#print axioms URTM.Annot.decOn_annot
#print axioms URTM.Annot.decOn_ncert
#print axioms URTM.Annot.no_URTMStrict_ncert
