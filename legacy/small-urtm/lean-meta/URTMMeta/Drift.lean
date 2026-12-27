/-
  片側に流れる表の停止は判定できる（T31、4 状態 2 記号の地図の「片側だけ」と F を 1 本で覆う一般定理）。**手書き**。

  表 U の各規則 [p, s, t, D, q] について φ(q) ≤ φ(p) + shift(D) を満たす φ : 状態 → ℤ があるとする
  （状態の図に、変位の和が負の閉路が無いことと同値）。このとき有限の ID からの U の停止は計算可能に判定できる。
  等式 shift(D) = φ(q) − φ(p) の場合が `PotentialBridge.lean` の `HasPotential`（地図の F）で、これはその一般化。
  状態数・記号数・可逆性は問わない。左右を反転した場合（正の閉路が無い）は鏡像 `mirT` で同じ上界に帰着する。

  紙の証明（I(c) = pos − φ(st) を「枠」と呼ぶ。φ は 0 ≤ φ ≤ W に正規化しておく）:
  1. 枠は 1 歩で減らない（`frame_step`）。ヘッドは [I, I + W] にいる。
  2. 枠 + W より右のセルは初期テープのまま（`right_untouched`）。
  3. 「状態が同じで、枠から右のテープが平行移動で一致する」2 つの配置は、同じ歩数で止まる（`tailEq_qrun`）。
     `qstep` は先頭一致の表引きなので、ここに決定性は要らない。
  4. だから止まる実行に、この意味で同じ配置は 2 度現れない（`no_tailEq_repeat`）。
  5. 類は（状態, 窓 [I, I + W] の中身, 枠の進みを D で打ち切った値）で決まる。D は入力の右端までの距離。
     枠が入力の右端を越えた後は、窓の右は全部空白だから（`drift_bound`）。

  閉路の形の仮定（`no_URTMStrict_noNegCycle`・`no_URTMStrict_noPosCycle`）では、φ(v) を「v で終わる歩道の重みの
  最小値」に取る。強連結は要らない。歩道の定義 `Walk` は `MapCF.Chain` と同じ形だが、`MapCF` は (3,2) の全数検査に
  依存するので取り込まず、ここで定義し直した。

  範囲: 一般定理は表についての全称。地図の 131,174 類（F の 12,143 と片側だけの 119,031）がこの仮定を満たすことは
  census の計算（`tools/lb42`）で、Lean の主張ではない。
-/
import URTMMeta.PotentialBridge
import Mathlib.Data.Int.LeastGreatest

namespace URTM.Drift
open URTM URTM.TwoState URTM.Meta URTM.Spec

/-! ## 1. 枠と 1 歩 -/

/-- 右向きのポテンシャル: どの規則でも φ(q) ≤ φ(p) + shift(D)、かつ 0 ≤ φ ≤ W。 -/
def HasDrift (tbl : List Quint) (φ : ℕ → ℤ) (W : ℕ) : Prop :=
  (∀ r ∈ tbl, φ r.q ≤ φ r.p + shift r.d) ∧ ∀ q, 0 ≤ φ q ∧ φ q ≤ (W : ℤ)

/-- 左向きのポテンシャル（`HasDrift` の鏡像）。 -/
def HasDriftL (tbl : List Quint) (φ : ℕ → ℤ) (W : ℕ) : Prop :=
  (∀ r ∈ tbl, φ r.q ≤ φ r.p - shift r.d) ∧ ∀ q, 0 ≤ φ q ∧ φ q ≤ (W : ℤ)

/-- 枠の左端 I(c) = pos − φ(st)。 -/
def dframe (φ : ℕ → ℤ) (c : QConf) : ℤ := c.pos - φ c.st

/-- 状態が同じで、枠から右のテープが平行移動で一致する。 -/
def TailEq (φ : ℕ → ℤ) (a b : QConf) : Prop :=
  a.st = b.st ∧ ∀ j : ℤ, 0 ≤ j → a.tape (dframe φ a + j) = b.tape (dframe φ b + j)

theorem TailEq.symm {φ : ℕ → ℤ} {a b : QConf} (h : TailEq φ a b) : TailEq φ b a :=
  ⟨h.1.symm, fun j hj => (h.2 j hj).symm⟩

theorem shift_ge (d : Dir) : -1 ≤ shift d := by cases d <;> simp [shift]

theorem shift_le (d : Dir) : shift d ≤ 1 := by cases d <;> simp [shift]

theorem shift_flipD (d : Dir) : shift (flipD d) = -shift d := by cases d <;> simp [shift, flipD]

theorem qstep_eq_map (tbl : List Quint) (c : QConf) :
    qstep tbl c = (find? tbl c.st (c.tape c.pos)).map
      (fun r => (⟨r.q, move r.d c.pos, write c.tape c.pos r.t⟩ : QConf)) := by
  unfold qstep
  cases find? tbl c.st (c.tape c.pos) <;> rfl

/-- 平行移動で一致する配置は、ヘッドの下の記号が同じ。 -/
theorem tailEq_read {φ : ℕ → ℤ} {W : ℕ} (hW : ∀ q, 0 ≤ φ q ∧ φ q ≤ (W : ℤ)) {a b : QConf}
    (h : TailEq φ a b) : a.tape a.pos = b.tape b.pos := by
  have h1 := h.2 (φ a.st) (hW a.st).1
  have ea : dframe φ a + φ a.st = a.pos := by unfold dframe; omega
  have eb : dframe φ b + φ a.st = b.pos := by unfold dframe; rw [h.1]; omega
  rw [ea, eb] at h1
  exact h1

/-- 平行移動で一致する配置は、一緒に止まるか、一緒に 1 歩進んで再び平行移動で一致する。 -/
theorem tailEq_step {tbl : List Quint} {φ : ℕ → ℤ} {W : ℕ} (hφ : HasDrift tbl φ W) {a b : QConf}
    (h : TailEq φ a b) :
    (qstep tbl a = none → qstep tbl b = none) ∧
    (∀ a', qstep tbl a = some a' → ∃ b', qstep tbl b = some b' ∧ TailEq φ a' b') := by
  have hrd := tailEq_read hφ.2 h
  have hst := h.1
  have hfind : find? tbl b.st (b.tape b.pos) = find? tbl a.st (a.tape a.pos) := by rw [hst, hrd]
  rw [qstep_eq_map tbl a, qstep_eq_map tbl b, hfind]
  cases hf : find? tbl a.st (a.tape a.pos) with
  | none => exact ⟨fun _ => rfl, fun a' ha => by simp at ha⟩
  | some r =>
    refine ⟨fun ha => by simp at ha, fun a' ha => ?_⟩
    have ea : (⟨r.q, move r.d a.pos, write a.tape a.pos r.t⟩ : QConf) = a' := Option.some.inj ha
    subst ea
    obtain ⟨hr, hp, -⟩ := find?_spec hf
    have hd := hφ.1 r hr
    rw [hp] at hd
    refine ⟨⟨r.q, move r.d b.pos, write b.tape b.pos r.t⟩, rfl, rfl, fun j hj => ?_⟩
    show write a.tape a.pos r.t (move r.d a.pos - φ r.q + j) =
      write b.tape b.pos r.t (move r.d b.pos - φ r.q + j)
    rw [Potential.move_eq_add_shift, Potential.move_eq_add_shift]
    have hj2 := h.2 (shift r.d + φ a.st - φ r.q + j) (by omega)
    unfold dframe at hj2
    have e1 : a.pos - φ a.st + (shift r.d + φ a.st - φ r.q + j) = a.pos + shift r.d - φ r.q + j := by
      omega
    have e2 : b.pos - φ b.st + (shift r.d + φ a.st - φ r.q + j) = b.pos + shift r.d - φ r.q + j := by
      rw [← hst]; omega
    rw [e1, e2] at hj2
    simp only [write]
    split_ifs <;> first | rfl | exact hj2 | (exfalso; omega)

/-- 平行移動で一致する配置は、同じ歩数で止まる。 -/
theorem tailEq_qrun {tbl : List Quint} {φ : ℕ → ℤ} {W : ℕ} (hφ : HasDrift tbl φ W) :
    ∀ (n : ℕ) (a b : QConf), TailEq φ a b → qrun tbl n a = none → qrun tbl n b = none := by
  intro n
  induction n with
  | zero => intro a b _ h; simp [qrun] at h
  | succ n ih =>
    intro a b hab h
    obtain ⟨h0, h1⟩ := tailEq_step hφ hab
    cases ha : qstep tbl a with
    | none => exact qrun_succ_none tbl n (h0 ha)
    | some a' =>
      obtain ⟨b', hb, hs⟩ := h1 a' ha
      rw [qrun_succ_some tbl n ha] at h
      rw [qrun_succ_some tbl n hb]
      exact ih a' b' hs h

section Run
variable {tbl : List Quint} {φ : ℕ → ℤ} {W : ℕ} {c : QConf} {T : ℕ}

/-- 止まる実行に、平行移動で一致する配置は 2 度現れない。 -/
theorem no_tailEq_repeat (hφ : HasDrift tbl φ W) (hR : QHaltRun tbl c T) (i j : ℕ) (hij : i < j)
    (hj : j ≤ T) (hs : TailEq φ (qtr tbl c j) (qtr tbl c i)) : False := by
  have h1 := tailEq_qrun hφ (T + 1 - j) _ _ hs (hR.run_from j hj)
  have h2 := hR.run_mid i (T + 1 - j) (by omega)
  rw [h2] at h1
  exact absurd h1 (by simp)

/-- 枠は 1 歩で減らない。 -/
theorem frame_step (hφ : HasDrift tbl φ W) (hR : QHaltRun tbl c T) (t : ℕ) (ht : t < T) :
    dframe φ (qtr tbl c t) ≤ dframe φ (qtr tbl c (t + 1)) := by
  obtain ⟨r, hr, hp, -, -, -, he⟩ := Pav73.rstep hR t ht
  have hd := hφ.1 r hr
  rw [hp] at hd
  rw [he]
  show (qtr tbl c t).pos - φ (qtr tbl c t).st ≤ move r.d (qtr tbl c t).pos - φ r.q
  rw [Potential.move_eq_add_shift]
  omega

theorem frame_mono (hφ : HasDrift tbl φ W) (hR : QHaltRun tbl c T) :
    ∀ t, t ≤ T → ∀ s, s ≤ t → dframe φ (qtr tbl c s) ≤ dframe φ (qtr tbl c t) := by
  intro t
  induction t with
  | zero =>
    intro _ s hs
    have e : s = 0 := by omega
    subst e
    exact le_refl _
  | succ t ih =>
    intro ht s hs
    by_cases e : s = t + 1
    · subst e; exact le_refl _
    · exact le_trans (ih (by omega) s (by omega)) (frame_step hφ hR t (by omega))

/-- 枠 + W より右のセルは初期テープのまま。 -/
theorem right_untouched (hφ : HasDrift tbl φ W) (hR : QHaltRun tbl c T) :
    ∀ t, t ≤ T → ∀ x, dframe φ (qtr tbl c t) + (W : ℤ) < x → (qtr tbl c t).tape x = c.tape x := by
  intro t
  induction t with
  | zero => intro _ x _; rfl
  | succ t ih =>
    intro ht x hx
    have hm := frame_step hφ hR t (by omega)
    obtain ⟨r, -, -, -, -, -, he⟩ := Pav73.rstep hR t (by omega)
    have hw := (hφ.2 (qtr tbl c t).st).2
    have hx' : dframe φ (qtr tbl c t) + (W : ℤ) < x := by omega
    have hpos : (qtr tbl c t).pos ≤ dframe φ (qtr tbl c t) + (W : ℤ) := by unfold dframe; omega
    have hne : x ≠ (qtr tbl c t).pos := by omega
    rw [he]
    change write (qtr tbl c t).tape (qtr tbl c t).pos r.t x = c.tape x
    simp only [write]
    split
    · next heq => exact False.elim (hne heq)
    · exact ih (by omega) x hx'

/-- **止まる実行の歩数の上界**（右向きのポテンシャル）。`b` は初期テープの空白でないセルの右端の上界。 -/
theorem drift_bound (hφ : HasDrift tbl φ W) (hR : QHaltRun tbl c T)
    {Qs : Finset ℕ} (h0 : c.st ∈ Qs) (hQ : ∀ r ∈ tbl, r.q ∈ Qs)
    {K : ℕ} (hK : ∀ r ∈ tbl, r.t < K) (hK0 : ∀ x, c.tape x < K)
    {b : ℤ} (hb : ∀ x, b < x → c.tape x = 0) :
    T + 1 ≤ Qs.card * (K ^ (W + 1) * ((b - c.pos).toNat + 1)) := by
  classical
  generalize hD : (b - c.pos).toNat = D
  let Q := {q : ℕ // q ∈ Qs}
  let F := Q × (Fin (W + 1) → Fin K) × Fin (D + 1)
  have hst := Pav73.run_st_mem hR h0 hQ
  have htp := Pav73.run_tape_lt hR hK hK0
  let enc : Fin (T + 1) → F := fun i =>
    (⟨(qtr tbl c i.val).st, hst i.val (by omega)⟩,
      fun k => ⟨(qtr tbl c i.val).tape (dframe φ (qtr tbl c i.val) + (k.val : ℤ)),
        htp i.val (by omega) _⟩,
      ⟨min (dframe φ (qtr tbl c i.val) - dframe φ c).toNat D, by omega⟩)
  have h0W := (hφ.2 c.st).2
  have hf0 : dframe φ c = c.pos - φ c.st := rfl
  have hsim : ∀ i j : Fin (T + 1), enc i = enc j →
      TailEq φ (qtr tbl c i.val) (qtr tbl c j.val) := by
    intro i j he
    have hs : (qtr tbl c i.val).st = (qtr tbl c j.val).st :=
      congrArg (fun x : F => x.1.val) he
    have hcl := congrArg (fun x : F => x.2.2.val) he
    change min (dframe φ (qtr tbl c i.val) - dframe φ c).toNat D =
      min (dframe φ (qtr tbl c j.val) - dframe φ c).toNat D at hcl
    have hfi : dframe φ c ≤ dframe φ (qtr tbl c i.val) :=
      frame_mono hφ hR i.val (by omega) 0 (by omega)
    have hfj : dframe φ c ≤ dframe φ (qtr tbl c j.val) :=
      frame_mono hφ hR j.val (by omega) 0 (by omega)
    refine ⟨hs, fun m hm => ?_⟩
    by_cases hmW : m ≤ (W : ℤ)
    · have hk := congrArg (fun x : F => (x.2.1 ⟨m.toNat, by omega⟩).val) he
      change (qtr tbl c i.val).tape (dframe φ (qtr tbl c i.val) + ((m.toNat : ℕ) : ℤ)) =
        (qtr tbl c j.val).tape (dframe φ (qtr tbl c j.val) + ((m.toNat : ℕ) : ℤ)) at hk
      rw [Int.toNat_of_nonneg hm] at hk
      exact hk
    · have hi' := right_untouched hφ hR i.val (by omega) (dframe φ (qtr tbl c i.val) + m) (by omega)
      have hj' := right_untouched hφ hR j.val (by omega) (dframe φ (qtr tbl c j.val) + m) (by omega)
      rw [hi', hj']
      have hcase : dframe φ (qtr tbl c i.val) = dframe φ (qtr tbl c j.val) ∨
          (b < dframe φ (qtr tbl c i.val) + m ∧ b < dframe φ (qtr tbl c j.val) + m) := by
        omega
      rcases hcase with e | ⟨e1, e2⟩
      · rw [e]
      · rw [hb _ e1, hb _ e2]
  have hinj : Function.Injective enc := by
    intro i j he
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact no_tailEq_repeat hφ hR i.val j.val hlt (by omega) (hsim j i he.symm)
    · exact no_tailEq_repeat hφ hR j.val i.val hgt (by omega) (hsim i j he)
  have hcard := Fintype.card_le_of_injective enc hinj
  simpa [F, Q, Fintype.card_prod, Fintype.card_fun] using hcard

/-- 上界を、初期テープの台 [a, b] の幅で述べた形（鏡像で左右を入れ替えられる）。 -/
theorem drift_bound_right (hφ : HasDrift tbl φ W) (hR : QHaltRun tbl c T)
    {Qs : Finset ℕ} (h0 : c.st ∈ Qs) (hQ : ∀ r ∈ tbl, r.q ∈ Qs)
    {K : ℕ} (hK : ∀ r ∈ tbl, r.t < K) (hK0 : ∀ x, c.tape x < K)
    {a b : ℤ} (ha : a ≤ c.pos) (hsupp : ∀ x, (x < a ∨ b < x) → c.tape x = 0) :
    T + 1 ≤ Qs.card * (K ^ (W + 1) * ((b - a).toNat + 1)) := by
  have h := drift_bound hφ hR h0 hQ hK hK0 (b := b) (fun x hx => hsupp x (Or.inr hx))
  exact le_trans h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

end Run

/-! ## 2. 鏡像: 左向きのポテンシャル -/

theorem hasDrift_mir {tbl : List Quint} {φ : ℕ → ℤ} {W : ℕ} (h : HasDriftL tbl φ W) :
    HasDrift (mirT tbl) φ W := by
  refine ⟨fun r hr => ?_, h.2⟩
  obtain ⟨r₀, h₀, rfl⟩ := mem_mirT hr
  have hd := h.1 r₀ h₀
  show φ r₀.q ≤ φ r₀.p + shift (flipD r₀.d)
  rw [shift_flipD]
  omega

theorem drift_bound_left {tbl : List Quint} {φ : ℕ → ℤ} {W : ℕ} {c : QConf} {T : ℕ}
    (hφ : HasDriftL tbl φ W) (hR : QHaltRun tbl c T)
    {Qs : Finset ℕ} (h0 : c.st ∈ Qs) (hQ : ∀ r ∈ tbl, r.q ∈ Qs)
    {K : ℕ} (hK : ∀ r ∈ tbl, r.t < K) (hK0 : ∀ x, c.tape x < K)
    {a b : ℤ} (hb : c.pos ≤ b) (hsupp : ∀ x, (x < a ∨ b < x) → c.tape x = 0) :
    T + 1 ≤ Qs.card * (K ^ (W + 1) * ((b - a).toNat + 1)) := by
  have h := drift_bound_right (hasDrift_mir hφ) (Pav73.haltRun_mir hR) (Qs := Qs) h0
    (fun r hr => by obtain ⟨r₀, h₀, rfl⟩ := mem_mirT hr; exact hQ r₀ h₀)
    (fun r hr => by obtain ⟨r₀, h₀, rfl⟩ := mem_mirT hr; exact hK r₀ h₀)
    (fun x => hK0 (-x)) (a := -b) (b := -a)
    (by show -b ≤ -c.pos; omega)
    (fun x hx => by show c.tape (-x) = 0; exact hsupp (-x) (by omega))
  rwa [show -a - -b = b - a by ring] at h

/-! ## 3. 有限 ID（zipper）の上の判定関数 -/

/-- 判定に回す歩数。`W` は表だけで決まる定数、残りは表と符号から計算できる。 -/
def driftBound (W : ℕ) (tbl : List Quint) (z : ZID) : ℕ :=
  (tbl.length + 1) * (nsymOf tbl z ^ (W + 1) * (z.2.1.length + z.2.2.length + 1))

def driftDecide (W : ℕ) (tbl : List Quint) (z : ZID) : Bool :=
  (zrun tbl (driftBound W tbl z) z).isNone

theorem driftBound_primrec (W : ℕ) (tbl : List Quint) : Primrec (driftBound W tbl) := by
  have zL := (Primrec.fst.comp Primrec.snd : Primrec fun z : ZID => z.2.1)
  have zR := (Primrec.snd.comp Primrec.snd : Primrec fun z : ZID => z.2.2)
  have hn : Primrec (nsymOf tbl) := nsymOf_primrec₂.comp (Primrec.const tbl) Primrec.id
  have hw : Primrec fun z : ZID => z.2.1.length + z.2.2.length + 1 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.list_length.comp zL)
      (Primrec.list_length.comp zR)) (Primrec.const 1)
  exact (Primrec.nat_mul.comp (Primrec.const (tbl.length + 1))
    (Primrec.nat_mul.comp (pow_primrec.comp hn (Primrec.const (W + 1))) hw)).of_eq fun _ => rfl

theorem driftDecide_primrec (W : ℕ) (tbl : List Quint) : Primrec (driftDecide W tbl) := by
  have hr : Primrec fun z : ZID => zrun tbl (driftBound W tbl z) z :=
    zrun_primrec_uniform.comp (Primrec.pair (Primrec.const tbl)
      (Primrec.pair (driftBound_primrec W tbl) Primrec.id))
  exact (Primrec.not.comp (Primrec.option_isSome.comp hr)).of_eq fun z => by
    unfold driftDecide
    cases zrun tbl (driftBound W tbl z) z <;> rfl

/-- 台の幅の形の上界から、zipper の上の有界停止を得る。 -/
theorem zhalts_iff_driftBound {tbl : List Quint} {W : ℕ}
    (hbound : ∀ (c : QConf) (T : ℕ), QHaltRun tbl c T → ∀ (Qs : Finset ℕ), c.st ∈ Qs →
      (∀ r ∈ tbl, r.q ∈ Qs) → ∀ (K : ℕ), (∀ r ∈ tbl, r.t < K) → (∀ x, c.tape x < K) →
      ∀ (a b : ℤ), a ≤ c.pos → c.pos ≤ b → (∀ x, (x < a ∨ b < x) → c.tape x = 0) →
      T + 1 ≤ Qs.card * (K ^ (W + 1) * ((b - a).toNat + 1)))
    (z : ZID) : ZHalts tbl z ↔ zrun tbl (driftBound W tbl z) z = none := by
  obtain ⟨st, L, R⟩ := z
  constructor
  · intro h
    rw [ZHalts_iff] at h
    obtain ⟨T, hR⟩ := qhalts_haltRun h
    have hL := lmax_append_left L R
    have hRm := lmax_append_right L R
    have hT := hbound _ T hR (insert st (tbl.map Quint.q).toFinset) (Finset.mem_insert_self _ _)
      (fun r hr => Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)))
      (nsymOf tbl (st, L, R))
      (fun r hr => by have := t_le_tmax hr; unfold nsymOf; omega)
      (fun x => by
        show tapeOf 0 L R x < max (tmax tbl + 1) (lmax (L ++ R) + 1)
        unfold tapeOf
        split
        · have := getD_le_lmax R (x - 0).toNat; omega
        · have := getD_le_lmax L (0 - 1 - x).toNat; omega)
      (-(L.length : ℤ)) (R.length : ℤ) (by show -(L.length : ℤ) ≤ 0; omega)
      (by show (0 : ℤ) ≤ R.length; omega)
      (fun x hx => by
        show tapeOf 0 L R x = 0
        unfold tapeOf
        split
        · exact getD_len R _ (by omega)
        · exact getD_len L _ (by omega))
    have hcard : (insert st (tbl.map Quint.q).toFinset).card ≤ tbl.length + 1 := by
      calc (insert st (tbl.map Quint.q).toFinset).card
          ≤ (tbl.map Quint.q).toFinset.card + 1 := Finset.card_insert_le _ _
        _ ≤ (tbl.map Quint.q).length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
        _ = tbl.length + 1 := by rw [List.length_map]
    have e : ((R.length : ℤ) - -(L.length : ℤ)).toNat = L.length + R.length := by omega
    rw [e] at hT
    rw [← qrun_realize tbl _ 0]
    apply qrun_none_mono tbl _ (T + 1) _ hR.dead
    show T + 1 ≤ (tbl.length + 1) * (nsymOf tbl (st, L, R) ^ (W + 1) * (L.length + R.length + 1))
    exact le_trans hT (Nat.mul_le_mul_right _ hcard)
  · intro h; exact ⟨_, h⟩

theorem zhalts_computable_of_driftBound {tbl : List Quint} {W : ℕ}
    (hiff : ∀ z, ZHalts tbl z ↔ zrun tbl (driftBound W tbl z) z = none) :
    ComputablePred (ZHalts tbl) := by
  refine ComputablePred.computable_iff.mpr
    ⟨driftDecide W tbl, (driftDecide_primrec W tbl).to_comp, ?_⟩
  funext z
  apply propext
  rw [hiff z]
  unfold driftDecide
  cases zrun tbl (driftBound W tbl z) z <;> simp

theorem zhalts_computable_right {tbl : List Quint} {φ : ℕ → ℤ} {W : ℕ} (hφ : HasDrift tbl φ W) :
    ComputablePred (ZHalts tbl) :=
  zhalts_computable_of_driftBound (W := W) (zhalts_iff_driftBound
    fun _ _ hR _ h0 hQ _ hK hK0 _ _ ha _ hsupp => drift_bound_right hφ hR h0 hQ hK hK0 ha hsupp)

theorem zhalts_computable_left {tbl : List Quint} {φ : ℕ → ℤ} {W : ℕ} (hφ : HasDriftL tbl φ W) :
    ComputablePred (ZHalts tbl) :=
  zhalts_computable_of_driftBound (W := W) (zhalts_iff_driftBound
    fun _ _ hR _ h0 hQ _ hK hK0 _ _ _ hb hsupp => drift_bound_left hφ hR h0 hQ hK hK0 hb hsupp)

/-! ## 4. φ の正規化（値を 0 以上 W 以下にそろえる） -/

theorem exists_abs_bound (φ : ℕ → ℤ) :
    ∀ l : List ℕ, ∃ B : ℕ, ∀ q ∈ l, -(B : ℤ) ≤ φ q ∧ φ q ≤ (B : ℤ)
  | [] => ⟨0, by simp⟩
  | a :: l => by
    obtain ⟨B, hB⟩ := exists_abs_bound φ l
    refine ⟨B + (φ a).natAbs, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with e | hq'
    · subst e; omega
    · have := hB q hq'; omega

/-- 規則ごとの重み `wt` についての不等式 φ(q) ≤ φ(p) + wt(r) は、φ を 0 以上 W 以下にそろえても保てる
    （表に現れる状態では定数だけずらし、現れない状態では 0 にする）。 -/
theorem normalize_pot {tbl : List Quint} {wt : Quint → ℤ} {φ : ℕ → ℤ}
    (h : ∀ r ∈ tbl, φ r.q ≤ φ r.p + wt r) :
    ∃ (φ' : ℕ → ℤ) (W : ℕ), (∀ r ∈ tbl, φ' r.q ≤ φ' r.p + wt r) ∧ ∀ q, 0 ≤ φ' q ∧ φ' q ≤ (W : ℤ) := by
  classical
  obtain ⟨B, hB⟩ := exists_abs_bound φ (tbl.map Quint.p ++ tbl.map Quint.q)
  refine ⟨fun q => if q ∈ tbl.map Quint.p ++ tbl.map Quint.q then φ q + (B : ℤ) else 0, 2 * B, ?_, ?_⟩
  · intro r hr
    have hp : r.p ∈ tbl.map Quint.p ++ tbl.map Quint.q :=
      List.mem_append_left _ (List.mem_map_of_mem hr)
    have hq : r.q ∈ tbl.map Quint.p ++ tbl.map Quint.q :=
      List.mem_append_right _ (List.mem_map_of_mem hr)
    have := h r hr
    simp only [if_pos hp, if_pos hq]
    omega
  · intro q
    by_cases hq : q ∈ tbl.map Quint.p ++ tbl.map Quint.q
    · have := hB q hq
      simp only [if_pos hq]
      omega
    · simp only [if_neg hq]
      omega

theorem hasDrift_of_le {tbl : List Quint} {φ : ℕ → ℤ}
    (h : ∀ r ∈ tbl, φ r.q ≤ φ r.p + shift r.d) : ∃ φ' W, HasDrift tbl φ' W := by
  obtain ⟨φ', W, h1, h2⟩ := normalize_pot (wt := fun r => shift r.d) h
  exact ⟨φ', W, h1, h2⟩

theorem hasDriftL_of_le {tbl : List Quint} {φ : ℕ → ℤ}
    (h : ∀ r ∈ tbl, φ r.q ≤ φ r.p - shift r.d) : ∃ φ' W, HasDriftL tbl φ' W := by
  obtain ⟨φ', W, h1, h2⟩ := normalize_pot (wt := fun r => -shift r.d) (φ := φ)
    (fun r hr => by have := h r hr; show φ r.q ≤ φ r.p + -shift r.d; omega)
  refine ⟨φ', W, fun r hr => ?_, h2⟩
  have h' : φ' r.q ≤ φ' r.p + -shift r.d := h1 r hr
  omega

/-! ## 5. 閉路の形の仮定からポテンシャルを作る -/

/-- 規則の列 w が状態 a から状態 b への歩道である（`MapCF.Chain` と同じ形）。 -/
inductive Walk (T : List Quint) : ℕ → List Quint → ℕ → Prop
  | nil (a : ℕ) : Walk T a [] a
  | cons {r : Quint} {w : List Quint} {b : ℕ} : r ∈ T → Walk T r.q w b → Walk T r.p (r :: w) b

/-- 歩道の重みの和。`wt r = shift r.d` なら変位。 -/
def wdisp (wt : Quint → ℤ) (w : List Quint) : ℤ := (w.map wt).sum

@[simp] theorem wdisp_nil (wt : Quint → ℤ) : wdisp wt [] = 0 := rfl

@[simp] theorem wdisp_cons (wt : Quint → ℤ) (r : Quint) (w : List Quint) :
    wdisp wt (r :: w) = wt r + wdisp wt w := by
  simp [wdisp]

@[simp] theorem wdisp_append (wt : Quint → ℤ) (u v : List Quint) :
    wdisp wt (u ++ v) = wdisp wt u + wdisp wt v := by
  simp [wdisp]

theorem wdisp_neg (wt : Quint → ℤ) (w : List Quint) :
    wdisp (fun r => -wt r) w = -wdisp wt w := by
  induction w with
  | nil => simp
  | cons r w ih =>
    simp only [wdisp_cons, ih]
    omega

theorem wdisp_ge {wt : Quint → ℤ} (hwt : ∀ r, -1 ≤ wt r) (w : List Quint) :
    -(w.length : ℤ) ≤ wdisp wt w := by
  induction w with
  | nil => simp
  | cons r w ih =>
    have := hwt r
    rw [wdisp_cons, List.length_cons]
    omega

theorem walk_append {T : List Quint} {a m b : ℕ} {u v : List Quint}
    (hu : Walk T a u m) (hv : Walk T m v b) : Walk T a (u ++ v) b := by
  induction hu with
  | nil => simpa using hv
  | cons hr _ ih => exact Walk.cons hr (ih hv)

theorem walk_split {T : List Quint} : ∀ {u v : List Quint} {a b : ℕ},
    Walk T a (u ++ v) b → ∃ m, Walk T a u m ∧ Walk T m v b
  | [], _, a, _, h => ⟨a, .nil a, h⟩
  | _ :: _, _, _, _, h => by
    simp only [List.cons_append] at h
    cases h with
    | cons hr h' =>
      obtain ⟨m, h1, h2⟩ := walk_split h'
      exact ⟨m, .cons hr h1, h2⟩

theorem walk_head {T : List Quint} {a b : ℕ} {r : Quint} {w : List Quint}
    (h : Walk T a (r :: w) b) : r.p = a := by
  cases h
  rfl

theorem walk_mem {T : List Quint} {a b : ℕ} {w : List Quint} (h : Walk T a w b) :
    ∀ r ∈ w, r ∈ T := by
  induction h with
  | nil => intro r hr; simp at hr
  | cons hr _ ih =>
    intro r' hr'
    rcases List.mem_cons.mp hr' with e | h'
    · rw [e]; exact hr
    · exact ih r' h'

theorem exists_dup {w : List Quint} (h : ¬ (w.map Quint.p).Nodup) :
    ∃ w₁ r w₂ r' w₃, w = w₁ ++ r :: w₂ ++ r' :: w₃ ∧ r.p = r'.p := by
  induction w with
  | nil => simp at h
  | cons r t ih =>
    rw [List.map_cons, List.nodup_cons, not_and_or, not_not] at h
    rcases h with h | h
    · obtain ⟨r', hr', hp⟩ := List.mem_map.mp h
      obtain ⟨s, v, rfl⟩ := List.append_of_mem hr'
      exact ⟨[], r, s, r', v, by simp, hp.symm⟩
    · obtain ⟨w₁, r₁, w₂, r', w₃, rfl, hp⟩ := ih h
      exact ⟨r :: w₁, r₁, w₂, r', w₃, by simp, hp⟩

/-- 単純な閉路の重みがすべて 0 以上なら、どの歩道にも、同じ端点で重みが元以下の単純な歩道がある。 -/
theorem simple_le {T : List Quint} {wt : Quint → ℤ}
    (hz : ∀ a w, Walk T a w a → w ≠ [] → (w.map Quint.p).Nodup → 0 ≤ wdisp wt w) :
    ∀ n (w : List Quint) a b, w.length ≤ n → Walk T a w b →
      ∃ w', Walk T a w' b ∧ (w'.map Quint.p).Nodup ∧ wdisp wt w' ≤ wdisp wt w := by
  intro n
  induction n with
  | zero =>
    intro w a b hl h
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw
    exact ⟨[], h, by simp, le_refl _⟩
  | succ n ih =>
    intro w a b hl h
    by_cases hnd : (w.map Quint.p).Nodup
    · exact ⟨w, h, hnd, le_refl _⟩
    obtain ⟨w₁, r, w₂, r', w₃, rfl, hp⟩ := exists_dup hnd
    simp only [List.length_append, List.length_cons] at hl
    obtain ⟨m, h1, h23⟩ := walk_split (by simpa only [List.append_assoc] using h)
    obtain ⟨m', h2, h3⟩ := walk_split (u := r :: w₂) (v := r' :: w₃) (by simpa using h23)
    have hm : m' = m := by rw [← walk_head h3, ← walk_head h2, hp]
    subst hm
    -- 閉じた部分 r :: w₂ の重みは 0 以上
    have hc : 0 ≤ wdisp wt (r :: w₂) := by
      obtain ⟨s, hs, hsn, hsd⟩ := ih (r :: w₂) m' m' (by simp; omega) h2
      rcases s with _ | ⟨s₀, s'⟩
      · exact hsd
      · exact le_trans (hz m' _ hs (by simp) hsn) hsd
    obtain ⟨w', hw', hn', hd'⟩ := ih (w₁ ++ r' :: w₃) a b (by simp; omega) (walk_append h1 h3)
    refine ⟨w', hw', hn', ?_⟩
    simp only [wdisp_append, wdisp_cons] at hc hd' ⊢
    omega

/-- **負の単純閉路が無ければポテンシャルがある**（重みは −1 以上）。φ(v) は v で終わる歩道の重みの最小値。 -/
theorem potential_of_nonneg {T : List Quint} {wt : Quint → ℤ} (hwt : ∀ r, -1 ≤ wt r)
    (hz : ∀ a w, Walk T a w a → w ≠ [] → (w.map Quint.p).Nodup → 0 ≤ wdisp wt w) :
    ∃ φ : ℕ → ℤ, ∀ r ∈ T, φ r.q ≤ φ r.p + wt r := by
  classical
  have hlow : ∀ a b w, Walk T a w b → -(T.length : ℤ) ≤ wdisp wt w := by
    intro a b w hw
    obtain ⟨w', hw', hn, hd⟩ := simple_le hz _ w a b le_rfl hw
    have hsub : (w'.map Quint.p).toFinset ⊆ (T.map Quint.p).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (walk_mem hw' r hr)
    have h1 := Finset.card_le_card hsub
    have e1 : (w'.map Quint.p).toFinset.card = w'.length :=
      (List.toFinset_card_of_nodup hn).trans (by simp)
    have h3 : (T.map Quint.p).toFinset.card ≤ (T.map Quint.p).length := List.toFinset_card_le _
    have e3 : (T.map Quint.p).length = T.length := by simp
    have h2 := wdisp_ge hwt w'
    omega
  have hex : ∀ v : ℕ, ∃ lb : ℤ, (∃ a w, Walk T a w v ∧ wdisp wt w = lb) ∧
      ∀ z : ℤ, (∃ a w, Walk T a w v ∧ wdisp wt w = z) → lb ≤ z := fun v =>
    Int.exists_least_of_bdd (P := fun d => ∃ a w, Walk T a w v ∧ wdisp wt w = d)
      ⟨-(T.length : ℤ), fun z hz' => by
        obtain ⟨a, w, hw, hd⟩ := hz'
        rw [← hd]
        exact hlow a v w hw⟩
      ⟨0, v, [], Walk.nil v, rfl⟩
  choose φ hφ1 hφ2 using hex
  refine ⟨φ, fun r hr => ?_⟩
  obtain ⟨a, w, hw, hd⟩ := hφ1 r.p
  have h := hφ2 r.q (wdisp wt (w ++ [r]))
    ⟨a, w ++ [r], walk_append hw (Walk.cons hr (Walk.nil _)), rfl⟩
  simp only [wdisp_append, wdisp_cons, wdisp_nil] at h
  omega

#print axioms tailEq_qrun
#print axioms drift_bound
#print axioms drift_bound_left
#print axioms potential_of_nonneg

end URTM.Drift

/-! ## 6. 主定理（`Spec.lean` の言葉で述べる） -/

namespace URTM.Spec
open URTM URTM.Meta URTM.Drift

/-- **片側に流れる表の停止は判定できる**: 決定的な表に、どの規則でも φ(q) ≤ φ(p) + shift(D)（負の閉路が無い）、
    またはどの規則でも φ(q) ≤ φ(p) − shift(D)（正の閉路が無い）を満たす φ があれば、有限 ID からの停止は
    計算可能に判定できる。状態数・記号数・可逆性は問わない。 -/
theorem halting_decidable_drift {tbl : List Quint} (hdet : Deterministic tbl) {φ : ℕ → ℤ}
    (h : (∀ r ∈ tbl, φ r.q ≤ φ r.p + shift r.d) ∨ (∀ r ∈ tbl, φ r.q ≤ φ r.p - shift r.d)) :
    ComputablePred fun x : ℤ × Code => Halts tbl (toID x.1 x.2) := by
  rcases h with h | h
  · obtain ⟨φ', W, hφ⟩ := hasDrift_of_le h
    exact Pav73.dec_of_zhalts hdet (zhalts_computable_right hφ)
  · obtain ⟨φ', W, hφ⟩ := hasDriftL_of_le h
    exact Pav73.dec_of_zhalts hdet (zhalts_computable_left hφ)

theorem no_UTM_drift {tbl : List Quint} (hdet : Deterministic tbl) {φ : ℕ → ℤ}
    (h : (∀ r ∈ tbl, φ r.q ≤ φ r.p + shift r.d) ∨ (∀ r ∈ tbl, φ r.q ≤ φ r.p - shift r.d)) :
    ¬ IsUTM tbl :=
  not_isUTM_of_halting_decidable (halting_decidable_drift hdet h)

theorem no_UTMStrict_drift {tbl : List Quint} (hdet : Deterministic tbl) {φ : ℕ → ℤ}
    (h : (∀ r ∈ tbl, φ r.q ≤ φ r.p + shift r.d) ∨ (∀ r ∈ tbl, φ r.q ≤ φ r.p - shift r.d)) :
    ¬ IsUTMStrict tbl :=
  fun hU => no_UTM_drift hdet h hU.isUTM

/-- 行き先が出発状態でない規則（出口）を除いた表 `staySrc tbl` に片側のポテンシャルがあれば、`tbl` は万能でない。 -/
theorem no_UTMStrict_staySrc_drift {tbl : List Quint} (hdet : Deterministic tbl) {φ : ℕ → ℤ}
    (h : (∀ r ∈ staySrc tbl, φ r.q ≤ φ r.p + shift r.d) ∨
      (∀ r ∈ staySrc tbl, φ r.q ≤ φ r.p - shift r.d)) :
    ¬ IsUTMStrict tbl :=
  fun hU => not_isUTM_of_halting_decidable (halting_decidable_of_staySrc hdet
    (halting_decidable_drift (staySrc_det hdet) h)) hU.isUTM

/-- **負の閉路が無い表は万能でない**: 決定的な表 U で、`staySrc U` の状態の図の単純な閉路（出発状態が重ならない
    閉じた歩道）の変位がすべて 0 以上なら、U は `IsUTMStrict` の意味で万能でない。
    強連結・状態数・記号数・可逆性は問わない。 -/
theorem no_URTMStrict_noNegCycle {U : List Quint} (hdet : Deterministic U)
    (hz : ∀ a w, Walk (staySrc U) a w a → w ≠ [] → (w.map Quint.p).Nodup →
      0 ≤ wdisp (fun r => shift r.d) w) :
    ¬ IsUTMStrict U := by
  obtain ⟨φ, hφ⟩ := potential_of_nonneg (wt := fun r => shift r.d) (fun r => shift_ge r.d) hz
  exact no_UTMStrict_staySrc_drift (φ := φ) hdet (Or.inl hφ)

/-- **正の閉路が無い表は万能でない**（上の鏡像）。 -/
theorem no_URTMStrict_noPosCycle {U : List Quint} (hdet : Deterministic U)
    (hz : ∀ a w, Walk (staySrc U) a w a → w ≠ [] → (w.map Quint.p).Nodup →
      wdisp (fun r => shift r.d) w ≤ 0) :
    ¬ IsUTMStrict U := by
  have hz' : ∀ a w, Walk (staySrc U) a w a → w ≠ [] → (w.map Quint.p).Nodup →
      0 ≤ wdisp (fun r => -shift r.d) w := by
    intro a w h1 h2 h3
    have h := hz a w h1 h2 h3
    have e : wdisp (fun r : Quint => -shift r.d) w = -wdisp (fun r => shift r.d) w :=
      wdisp_neg _ w
    rw [e]
    omega
  obtain ⟨φ, hφ⟩ := potential_of_nonneg (wt := fun r => -shift r.d)
    (fun r => by have := shift_le r.d; show -1 ≤ -shift r.d; omega) hz'
  refine no_UTMStrict_staySrc_drift (φ := φ) hdet (Or.inr fun r hr => ?_)
  have h' : φ r.q ≤ φ r.p + -shift r.d := hφ r hr
  omega

/-! ### 仮定が空虚でないこと -/

/-- 変位 0 の閉路（0 → 1 → 0）と変位 +1 の閉路（0 → 0）が混じる表。負の閉路は無い。
    `HasPotential`（閉路の変位がすべて 0）にも、閉路の変位がすべて正の場合にも当たらない。 -/
private def exD : List Quint := [⟨0, 0, 1, .R, 1⟩, ⟨1, 0, 1, .L, 0⟩, ⟨0, 1, 1, .R, 0⟩]

example : ¬ IsUTMStrict exD :=
  no_UTMStrict_drift (φ := fun v => (v : ℤ)) (by simp [exD, Deterministic])
    (Or.inl (by simp [exD, shift]))

example : ¬ ∃ φ, Potential.HasPotential exD φ := by
  rintro ⟨φ, h⟩
  have := h ⟨0, 1, 1, .R, 0⟩ (by simp [exD])
  simp [shift] at this

#print axioms halting_decidable_drift
#print axioms no_UTMStrict_staySrc_drift
#print axioms no_URTMStrict_noNegCycle
#print axioms no_URTMStrict_noPosCycle

end URTM.Spec
