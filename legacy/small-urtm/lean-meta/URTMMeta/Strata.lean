/-
  層に分かれる表の停止は判定できる（T32、`Drift.lean` の片側の定理と `FourC.lean` の 2 つの塊を 1 本にまとめる一般定理）。**手書き**。

  決定的な表 V（書く記号は 0 と σ）を考える。
    * 閉じた状態の集合 PI（PI から出る規則は PI へ入る）があって、PI の状態には 0 と σ の両方に規則がある。
      PI に入った実行は止まらない。
    * 状態に順位 ρ を付ける。PI に入らない規則（行き先が PI の外）は順位を上げない。PI に入る規則には何も課さない。
    * PI に入らない規則のうち順位 k の中だけを回るもの（出発も行き先も順位 k）に、片側のポテンシャルがある
      （層ごとに右向きでも左向きでもよい）。
  このとき、記号が 0 と σ だけの有限 ID からの V の停止は計算可能に判定できる（`decOn_strata`）。

  証明は順位についての帰納法。いちばん上の層の中だけの表は `Drift.zhalts_computable_right`／`left` で判定でき、
  下の層の表は帰納法の仮定で判定できる。2 つをつなぐのは `decOn_two_block` で、上の層で止まった配置（出口）を
  有界でない探索で求めて下の判定器へ渡す。上の判定器が「止まる」と答えたときだけ探索するので必ず終わる。
  `decOn_two_block` は `FourC.two_block_halting_computable` と同じ証明で、仮定を「両側が 3 状態 2 記号の RTM」から
  「両側の停止が判定できる」に替えたもの。`FourC` は (3,2) の全数検査に依存するので取り込まず、要る補題を
  ここで証明し直した（決定性は `Spec.Deterministic` で受ける）。

  状態数・可逆性は問わない。層が 1 つで PI が空なら `Drift` の定理。どの層でも φ を定数に取れる場合（層の中の移動が
  「右ととどまる」だけか「左ととどまる」だけ）は、強連結成分ごとに順位を付ければ地図の S の条件に当たる。
  どの層でも不等式が等式で成り立つ場合（層の中の閉路の変位がすべて 0）は地図の F の条件に当たる。

  範囲: 一般定理は表についての全称。どの機械がこの仮定を満たすかは計算（`tools/lb42`）で、Lean の主張ではない。
-/
import URTMMeta.Drift

namespace URTM.Strata
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift

/-! ## 1. 表引きと絞り込み -/

theorem find?_of_mem {V : List Quint} (hdet : Deterministic V) {r : Quint} (hr : r ∈ V) :
    find? V r.p r.s = some r := by
  unfold find?
  cases h : V.find? (fun x => x.p == r.p && x.s == r.s) with
  | none =>
    have h2 := List.find?_eq_none.mp h r hr
    simp at h2
  | some x =>
    have hx := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    rw [hdet x hm r hr hx.1 hx.2]

theorem find?_filter_some {V : List Quint} {P : Quint → Bool} {p s : Nat} {r : Quint}
    (h : find? V p s = some r) (hP : P r = true) : find? (V.filter P) p s = some r := by
  unfold find? at h ⊢
  induction V with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.find?_cons] at h
    by_cases hx : (x.p == p && x.s == s) = true
    · rw [hx] at h
      simp only [Option.some.injEq] at h
      subst h
      rw [List.filter_cons_of_pos hP]
      simp [hx]
    · rw [Bool.not_eq_true] at hx
      rw [hx] at h
      by_cases hPx : P x = true
      · rw [List.filter_cons_of_pos hPx, List.find?_cons, hx]; exact ih h
      · rw [List.filter_cons_of_neg hPx]; exact ih h

theorem det_filter {V : List Quint} (hdet : Deterministic V) (P : Quint → Bool) :
    Deterministic (V.filter P) :=
  fun r₁ h₁ r₂ h₂ => hdet r₁ (List.mem_filter.mp h₁).1 r₂ (List.mem_filter.mp h₂).1

theorem zstep_filter_sub {V : List Quint} (hdet : Deterministic V) {P : Quint → Bool}
    {z z' : ZID} (h : zstep (V.filter P) z = some z') : zstep V z = some z' := by
  rw [zstep_eq] at h ⊢
  cases hf : find? (V.filter P) z.1 (z.2.2.headD 0) with
  | none => rw [hf] at h; simp at h
  | some r =>
    rw [hf] at h
    obtain ⟨hm, hp, hs⟩ := find?_spec hf
    have hV := find?_of_mem hdet (List.mem_filter.mp hm).1
    rw [hp, hs] at hV
    rw [hV]
    exact h

/-- `V.filter P` が止まらない間は、V の実行と一致する。 -/
theorem zrun_filter_eq {V : List Quint} (hdet : Deterministic V) (P : Quint → Bool) :
    ∀ n (x : ZID), zrun (V.filter P) n x ≠ none → zrun V n x = zrun (V.filter P) n x := by
  intro n
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    simp only [zrun] at hx ⊢
    cases h : zstep (V.filter P) x with
    | none => rw [h] at hx; exact absurd rfl hx
    | some y =>
      rw [h] at hx
      rw [zstep_filter_sub hdet h]
      exact ih y hx

/-! ## 2. 実行の継ぎ足しと 1 歩 -/

theorem zrun_add (T : List Quint) :
    ∀ n m (z : ZID), zrun T (n + m) z = (zrun T n z).bind (zrun T m) := by
  intro n
  induction n with
  | zero => intro m z; simp [zrun]
  | succ n ih =>
    intro m z
    rw [Nat.succ_add]
    simp only [zrun]
    cases zstep T z with
    | none => rfl
    | some y => exact ih m y

theorem ZHalts_of_zrun {T : List Quint} {n : Nat} {z w : ZID} (h : zrun T n z = some w) :
    ZHalts T z ↔ ZHalts T w := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 := zrun_add T m n z
    rw [hm] at h1
    have h2 := zrun_add T n m z
    rw [h, Nat.add_comm] at h2
    rw [h1] at h2
    exact h2.symm
  · rintro ⟨m, hm⟩
    exact ⟨n + m, by rw [zrun_add, h]; exact hm⟩

/-- 止まる ⟺ 1 歩で止まるか、1 歩後の ID から止まる。 -/
theorem ZHalts_step (tbl : List Quint) (z : ZID) :
    ZHalts tbl z ↔ (match zstep tbl z with | none => True | some z' => ZHalts tbl z') := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => simp [zrun] at hn
    | succ n =>
      cases h : zstep tbl z with
      | none => trivial
      | some z' =>
        simp only [zrun, h] at hn
        exact ⟨n, hn⟩
  · intro hh
    cases h : zstep tbl z with
    | none => exact ⟨1, by simp [zrun, h]⟩
    | some z' =>
      rw [h] at hh
      obtain ⟨n, hn⟩ := hh
      exact ⟨n + 1, by simp [zrun, h, hn]⟩

theorem mv_st (o : Nat × Nat × Nat) (z : ZID) : (mv o z).1 = o.2.2 := by
  unfold mv; split
  · rfl
  · split <;> rfl

theorem mv_L {r : Quint} (h : r.d = .L) (st : Nat) (L R : List Nat) :
    mv (rhs r) (st, L, R) = (r.q, L.tail, L.headD 0 :: r.t :: R.tail) := by
  simp [mv, rhs, dnum, h]

theorem mv_Z {r : Quint} (h : r.d = .Z) (st : Nat) (L R : List Nat) :
    mv (rhs r) (st, L, R) = (r.q, L, r.t :: R.tail) := by
  simp [mv, rhs, dnum, h]

theorem mv_R {r : Quint} (h : r.d = .R) (st : Nat) (L R : List Nat) :
    mv (rhs r) (st, L, R) = (r.q, r.t :: L, R.tail) := by
  simp [mv, rhs, dnum, h]

theorem zstep_st {tbl : List Quint} {z z' : ZID} (h : zstep tbl z = some z') :
    ∃ r ∈ tbl, r.p = z.1 ∧ z'.1 = r.q := by
  rw [zstep_eq] at h
  cases hf : find? tbl z.1 (z.2.2.headD 0) with
  | none => rw [hf] at h; simp at h
  | some r =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨hm, hp, _⟩ := find?_spec hf
    exact ⟨r, hm, hp, by rw [← h, mv_st]; rfl⟩

/-! ## 3. 2 記号の ID -/

/-- 記号が 0 と σ だけの ID。 -/
def Sym2 (σ : Nat) (z : ZID) : Prop := ∀ a ∈ z.2.1 ++ z.2.2, a = 0 ∨ a = σ

theorem headD_zero_or_mem (l : List Nat) : l.headD 0 = 0 ∨ l.headD 0 ∈ l := by
  cases l with
  | nil => exact Or.inl rfl
  | cons a l => exact Or.inr (by simp)

theorem sym2_head {σ : Nat} {z : ZID} (hz : Sym2 σ z) : z.2.2.headD 0 = 0 ∨ z.2.2.headD 0 = σ := by
  rcases headD_zero_or_mem z.2.2 with h | h
  · exact Or.inl h
  · exact hz _ (List.mem_append_right _ h)

theorem sym2_mv {σ : Nat} {r : Quint} (ht : r.t = 0 ∨ r.t = σ) {z : ZID} (hz : Sym2 σ z) :
    Sym2 σ (mv (rhs r) z) := by
  obtain ⟨st, L, R⟩ := z
  have hL : ∀ a ∈ L, a = 0 ∨ a = σ := fun a h => hz a (List.mem_append_left _ h)
  have hR : ∀ a ∈ R, a = 0 ∨ a = σ := fun a h => hz a (List.mem_append_right _ h)
  have hLt : ∀ a ∈ L.tail, a = 0 ∨ a = σ := fun a h => hL a (List.mem_of_mem_tail h)
  have hRt : ∀ a ∈ R.tail, a = 0 ∨ a = σ := fun a h => hR a (List.mem_of_mem_tail h)
  have hh : L.headD 0 = 0 ∨ L.headD 0 = σ := by
    rcases headD_zero_or_mem L with h | h
    · exact Or.inl h
    · exact hL _ h
  cases hdr : r.d with
  | L =>
    rw [mv_L hdr]
    show ∀ a ∈ L.tail ++ (L.headD 0 :: r.t :: R.tail), a = 0 ∨ a = σ
    rw [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_cons]
    exact ⟨hLt, hh, ht, hRt⟩
  | Z =>
    rw [mv_Z hdr]
    show ∀ a ∈ L ++ (r.t :: R.tail), a = 0 ∨ a = σ
    rw [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨hL, ht, hRt⟩
  | R =>
    rw [mv_R hdr]
    show ∀ a ∈ (r.t :: L) ++ R.tail, a = 0 ∨ a = σ
    rw [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨⟨ht, hL⟩, hRt⟩

theorem zstep_sym2 {V : List Quint} {σ : Nat} (ht : ∀ r ∈ V, r.t = 0 ∨ r.t = σ) {z z' : ZID}
    (hz : Sym2 σ z) (h : zstep V z = some z') : Sym2 σ z' := by
  rw [zstep_eq] at h
  cases hf : find? V z.1 (z.2.2.headD 0) with
  | none => rw [hf] at h; simp at h
  | some r =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rw [← h]
    exact sym2_mv (ht r (find?_spec hf).1) hz

theorem zrun_sym2 {V : List Quint} {σ : Nat} (ht : ∀ r ∈ V, r.t = 0 ∨ r.t = σ) :
    ∀ n (z z' : ZID), Sym2 σ z → zrun V n z = some z' → Sym2 σ z' := by
  intro n
  induction n with
  | zero => intro z z' hz h; simp only [zrun, Option.some.injEq] at h; subst h; exact hz
  | succ n ih =>
    intro z z' hz h
    simp only [zrun] at h
    cases hs : zstep V z with
    | none => rw [hs] at h; simp at h
    | some y => rw [hs] at h; exact ih y z' (zstep_sym2 ht hz hs) h

/-- 記号を 0 と σ に写す（0 はそのまま、それ以外は σ）。 -/
def sanS (σ a : Nat) : Nat := (1 - (1 - a)) * σ

def san (σ : Nat) (z : ZID) : ZID := (z.1, z.2.1.map (sanS σ), z.2.2.map (sanS σ))

theorem sanS_eq (σ a : Nat) : sanS σ a = if a = 0 then 0 else σ := by
  unfold sanS
  by_cases h : a = 0
  · simp [h]
  · have : 1 - a = 0 := by omega
    simp [h, this]

theorem san_primrec (σ : Nat) : Primrec (san σ) := by
  have hc : Primrec (sanS σ) :=
    Primrec.nat_mul.comp (Primrec.nat_sub.comp (Primrec.const 1)
      (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)) (Primrec.const σ)
  exact Primrec.pair Primrec.fst (Primrec.pair
    (Primrec.list_map (Primrec.fst.comp Primrec.snd) (hc.comp Primrec.snd).to₂)
    (Primrec.list_map (Primrec.snd.comp Primrec.snd) (hc.comp Primrec.snd).to₂))

theorem san_sym2 (σ : Nat) (z : ZID) : Sym2 σ (san σ z) := by
  intro a ha
  simp only [san, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩ | ⟨b, _, rfl⟩ <;> rw [sanS_eq] <;> split <;> simp

theorem san_id {σ : Nat} (hσ : σ ≠ 0) {z : ZID} (hz : Sym2 σ z) : san σ z = z := by
  obtain ⟨st, L, R⟩ := z
  have hfix : ∀ l : List Nat, (∀ a ∈ l, a = 0 ∨ a = σ) → l.map (sanS σ) = l := by
    intro l hl
    conv => rhs; rw [← List.map_id l]
    apply List.map_congr_left
    intro a ha
    rw [sanS_eq]
    rcases hl a ha with h | h
    · simp [h]
    · subst h; simp [hσ]
  simp only [san]
  rw [hfix L (fun a ha => hz a (List.mem_append_left _ ha)),
    hfix R (fun a ha => hz a (List.mem_append_right _ ha))]

/-! ## 4. 判定可能性と 2 つの塊 -/

/-- 記号が 0 と σ だけの ID の上で、停止が計算可能に判定できる。 -/
def DecOn (σ : Nat) (V : List Quint) : Prop :=
  ∃ f : ZID → Bool, Computable f ∧ ∀ z, Sym2 σ z → (ZHalts V z ↔ f z = true)

theorem decOn_of_computablePred {σ : Nat} {V : List Quint} (h : ComputablePred (ZHalts V)) :
    DecOn σ V := by
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp h
  exact ⟨f, hf, fun z _ => iff_of_eq (congrFun hfe z)⟩

/-- 出発状態が P を満たす規則。 -/
def blockIn (V : List Quint) (P : Nat → Bool) : List Quint := V.filter fun r => P r.p

/-- 行き先が P を満たさない規則。 -/
def blockOut (V : List Quint) (P : Nat → Bool) : List Quint := V.filter fun r => !P r.q

section
variable {V : List Quint} {P : Nat → Bool}

theorem zstep_blockIn {z : ZID} (hz : P z.1 = true) : zstep (blockIn V P) z = zstep V z := by
  rw [zstep_eq, zstep_eq]
  cases hf : find? V z.1 (z.2.2.headD 0) with
  | none =>
    have : find? (blockIn V P) z.1 (z.2.2.headD 0) = none := by
      unfold blockIn find?
      unfold find? at hf
      rw [List.find?_eq_none] at hf ⊢
      intro x hx
      exact hf x (List.mem_filter.mp hx).1
    rw [this]
  | some r =>
    obtain ⟨_, hp, _⟩ := find?_spec hf
    have : find? (blockIn V P) z.1 (z.2.2.headD 0) = some r :=
      find?_filter_some hf (by simp [hp, hz])
    rw [this]

/-- P の状態から始めた実行は、`blockIn` の実行と一致する。 -/
theorem zrun_blockIn (hcl : ∀ r ∈ V, P r.p = true → P r.q = true) :
    ∀ n (z : ZID), P z.1 = true → zrun (blockIn V P) n z = zrun V n z := by
  intro n
  induction n with
  | zero => intro z _; rfl
  | succ n ih =>
    intro z hz
    simp only [zrun]
    rw [zstep_blockIn hz]
    cases h : zstep V z with
    | none => rfl
    | some y =>
      obtain ⟨r, hr, hp, hq⟩ := zstep_st h
      exact ih y (by rw [hq]; exact hcl r hr (by rw [hp]; exact hz))

/-- `blockOut` が止まる配置で V が動くなら、P の状態へ出る。 -/
theorem exit_blockOut {w w' : ZID} (hP : zstep (blockOut V P) w = none)
    (hV : zstep V w = some w') : P w'.1 = true := by
  rw [zstep_eq] at hP hV
  cases hf : find? V w.1 (w.2.2.headD 0) with
  | none => rw [hf] at hV; simp at hV
  | some r =>
    rw [hf] at hV
    simp only [Option.map_some, Option.some.injEq] at hV
    rw [← hV, mv_st]
    show P r.q = true
    by_contra hq
    have : find? (blockOut V P) w.1 (w.2.2.headD 0) = some r :=
      find?_filter_some hf (by simp [hq])
    rw [this] at hP
    simp at hP

end

/-- **2 つの塊に分かれる表**: P が閉じていて（P から出る規則は P へ入る）、P から出る規則の表と、P へ入らない規則の表の
    停止がどちらも判定できるなら、もとの表の停止も判定できる。 -/
theorem decOn_two_block {V : List Quint} {P : Nat → Bool} {σ : Nat}
    (hdet : Deterministic V) (hcl : ∀ r ∈ V, P r.p = true → P r.q = true)
    (ht : ∀ r ∈ V, r.t = 0 ∨ r.t = σ) (hσ : σ ≠ 0)
    (HP : DecOn σ (blockOut V P)) (HQ : DecOn σ (blockIn V P)) : DecOn σ V := by
  classical
  obtain ⟨fP, hfPc, hfP⟩ := HP
  obtain ⟨fQ, hfQc, hfQ⟩ := HQ
  have htP : ∀ r ∈ (blockOut V P), r.t = 0 ∨ r.t = σ := fun r hr => ht r (List.mem_filter.mp hr).1
  -- 探索の関数と、出口からの答え
  let hh : ZID → ℕ → Option ZID := fun y n =>
    bif fP y then (bif !(zrun (blockOut V P) (n + 1) y).isSome then zrun (blockOut V P) n y else none)
    else some y
  let kk : ZID → ZID → Bool := fun y w => bif fP y then (zstep V w).elim true fQ else false
  -- 2 記号の配置で、上の塊で止まった配置からの答えは V の停止と一致する
  have key : ∀ y : ZID, Sym2 σ y → ∀ (n : ℕ) (w : ZID),
      zrun (blockOut V P) n y = some w → zstep (blockOut V P) w = none →
      (ZHalts V y ↔ (zstep V w).elim true fQ = true) := by
    intro y hy n w hn hw
    have hVn : zrun V n y = some w := by
      have hne : zrun (blockOut V P) n y ≠ none := by rw [hn]; simp
      have := zrun_filter_eq hdet (fun r => !P r.q) n y hne
      rw [this]; exact hn
    rw [ZHalts_of_zrun hVn, ZHalts_step]
    have hwsym := zrun_sym2 htP n y w hy hn
    cases h : zstep V w with
    | none => simp
    | some w' =>
      simp only [Option.elim]
      have hq := exit_blockOut hw h
      rw [← hfQ w' (zstep_sym2 ht hwsym h)]
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m, by rw [zrun_blockIn hcl m w' hq]; exact hm⟩
      · rintro ⟨m, hm⟩; exact ⟨m, by rw [← zrun_blockIn hcl m w' hq]; exact hm⟩
  -- 判定の関数（2 記号に写してから）
  refine ⟨fun x => decide (ZHalts V (san σ x)), ?_, ?_⟩
  · have hzr : Primrec fun p : ZID × ℕ => zrun (blockOut V P) p.2 p.1 :=
      zrun_primrec_uniform.comp (Primrec.pair (Primrec.const (blockOut V P))
        (Primrec.pair Primrec.snd Primrec.fst))
    have hzr1 : Primrec fun p : ZID × ℕ => zrun (blockOut V P) (p.2 + 1) p.1 :=
      zrun_primrec_uniform.comp (Primrec.pair (Primrec.const (blockOut V P))
        (Primrec.pair (Primrec.succ.comp Primrec.snd) Primrec.fst))
    have hin : Primrec fun p : ZID × ℕ =>
        bif !(zrun (blockOut V P) (p.2 + 1) p.1).isSome then zrun (blockOut V P) p.2 p.1 else none :=
      Primrec.cond (Primrec.not.comp (Primrec.option_isSome.comp hzr1)) hzr (Primrec.const none)
    have hs := (san_primrec σ).to_comp
    have hhC : Computable₂ fun x n => hh (san σ x) n := by
      have := Computable.cond (hfPc.comp (hs.comp Computable.fst))
        (hin.to_comp.comp (Computable.pair (hs.comp Computable.fst) Computable.snd))
        (Computable.option_some.comp (hs.comp Computable.fst))
      exact this.to₂
    have hkC : Computable₂ fun x w => kk (san σ x) w := by
      have he : Computable fun p : ZID × ZID => (zstep V p.2).elim true fQ := by
        have := Computable.option_casesOn ((zstep_primrec V).to_comp.comp Computable.snd)
          (Computable.const true)
          (show Computable fun q : (ZID × ZID) × ZID => fQ q.2 from hfQc.comp Computable.snd).to₂
        exact this.of_eq fun p => by cases zstep V p.2 <;> rfl
      have := Computable.cond (hfPc.comp (hs.comp Computable.fst)) he (Computable.const false)
      exact this.to₂
    have hF := Partrec.map (Partrec.rfindOpt hhC) hkC
    -- 2 記号の配置 y では、探索して出口から答えた値は V の停止に等しい
    have main : ∀ y : ZID, Sym2 σ y →
        (Nat.rfindOpt (hh y)).map (kk y) = Part.some (decide (ZHalts V y)) := by
      intro y hysym
      apply Part.eq_some_iff.mpr
      rw [Part.mem_map_iff]
      cases hfy : fP y with
      | false =>
        have hdom : (Nat.rfindOpt (hh y)).Dom :=
          Nat.rfindOpt_dom.mpr ⟨0, y, by simp [hh, hfy]⟩
        refine ⟨_, Part.get_mem hdom, ?_⟩
        have hno : ¬ ZHalts V y := by
          rintro ⟨m, hm⟩
          have hPn : ¬ ZHalts (blockOut V P) y := fun h => by
            have := (hfP y hysym).mp h; rw [hfy] at this; exact Bool.false_ne_true this
          have hne : zrun (blockOut V P) m y ≠ none := fun h0 => hPn ⟨m, h0⟩
          have := zrun_filter_eq hdet (fun r => !P r.q) m y hne
          rw [this] at hm
          exact hne hm
        simp [kk, hfy, hno]
      | true =>
        have hPh : ZHalts (blockOut V P) y := (hfP y hysym).mpr hfy
        obtain ⟨n0, hn0⟩ := hPh
        obtain ⟨m, b, hm, hb⟩ := zrun_none_last (blockOut V P) n0 y hn0
        have hdom : (Nat.rfindOpt (hh y)).Dom := by
          refine Nat.rfindOpt_dom.mpr ⟨m, b, ?_⟩
          have h1 : zrun (blockOut V P) (m + 1) y = none := zrun_stop (blockOut V P) m y b hm hb
          simp [hh, hfy, h1, hm]
        refine ⟨_, Part.get_mem hdom, ?_⟩
        obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
        set w := (Nat.rfindOpt (hh y)).get hdom
        have hn' : hh y n = some w := hn
        simp only [hh, hfy, cond_true] at hn'
        cases h1 : (zrun (blockOut V P) (n + 1) y).isSome with
        | true => rw [h1] at hn'; simp at hn'
        | false =>
          rw [h1] at hn'
          simp only [Bool.not_false, cond_true] at hn'
          have h3 : zrun (blockOut V P) (n + 1) y = none := by
            cases h4 : zrun (blockOut V P) (n + 1) y with
            | none => rfl
            | some _ => rw [h4] at h1; simp at h1
          have hw : zstep (blockOut V P) w = none := by
            have h2 := zrun_add (blockOut V P) n 1 y
            rw [hn', h3] at h2
            simp only [Option.bind_some, zrun] at h2
            cases h5 : zstep (blockOut V P) w with
            | none => rfl
            | some _ => rw [h5] at h2; simp at h2
          have hk := key y hysym n w hn' hw
          simp only [kk, hfy, cond_true]
          cases hv : (zstep V w).elim true fQ with
          | true => simp [hk.mpr hv]
          | false =>
            have : ¬ ZHalts V y := fun h => by
              have := hk.mp h; rw [hv] at this; exact Bool.false_ne_true this
            simp [this]
    refine hF.of_eq fun x => ?_
    show _ = Part.some (decide (ZHalts V (san σ x)))
    exact main _ (san_sym2 σ x)
  · intro z hz
    show ZHalts V z ↔ decide (ZHalts V (san σ z)) = true
    rw [san_id hσ hz]
    simp

/-! ## 5. 止まらない塊 -/

/-- 閉じた P の状態に 0 と σ の両方の規則があれば、P の状態から始めた 2 記号の実行は止まらない。 -/
theorem zrun_total {σ : Nat} {V : List Quint} {P : Nat → Bool}
    (hcl : ∀ r ∈ V, P r.p = true → P r.q = true) (ht : ∀ r ∈ V, r.t = 0 ∨ r.t = σ)
    (htot : ∀ q, P q = true → (find? V q 0).isSome = true ∧ (find? V q σ).isSome = true) :
    ∀ n (z : ZID), Sym2 σ z → P z.1 = true → zrun V n z ≠ none := by
  intro n
  induction n with
  | zero => intro z _ _; simp [zrun]
  | succ n ih =>
    intro z hz hp
    have hsome : (find? V z.1 (z.2.2.headD 0)).isSome = true := by
      rcases sym2_head hz with h | h
      · rw [h]; exact (htot z.1 hp).1
      · rw [h]; exact (htot z.1 hp).2
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
    have hstep : zstep V z = some (mv (rhs r) z) := by rw [zstep_eq, hr]; rfl
    obtain ⟨hm, hpp, _⟩ := find?_spec hr
    have hnext : P (mv (rhs r) z).1 = true := by
      rw [mv_st]
      exact hcl r hm (by rw [hpp]; exact hp)
    have := ih _ (sym2_mv (ht r hm) hz) hnext
    simpa [zrun, hstep] using this

/-- **止まらない塊**: 閉じた P の状態に 0 と σ の両方の規則があるとき、P から出る規則の表の停止は判定できる
    （P の状態からは止まらず、それ以外の状態では規則が無いのですぐ止まる）。 -/
theorem decOn_total {σ : Nat} {V : List Quint} {P : Nat → Bool}
    (hcl : ∀ r ∈ V, P r.p = true → P r.q = true) (ht : ∀ r ∈ V, r.t = 0 ∨ r.t = σ)
    (htot : ∀ q, P q = true → (find? V q 0).isSome = true ∧ (find? V q σ).isSome = true) :
    DecOn σ (blockIn V P) := by
  refine ⟨fun z => !(zstep (blockIn V P) z).isSome,
    (Primrec.not.comp (Primrec.option_isSome.comp (zstep_primrec _))).to_comp, fun z hz => ?_⟩
  show ZHalts (blockIn V P) z ↔ (!(zstep (blockIn V P) z).isSome) = true
  cases hs : zstep (blockIn V P) z with
  | none => exact ⟨fun _ => rfl, fun _ => ⟨1, by simp [zrun, hs]⟩⟩
  | some z' =>
    refine ⟨fun hH => ?_, fun h => by simp at h⟩
    exfalso
    obtain ⟨n, hn⟩ := hH
    obtain ⟨r, hr, hp, -⟩ := zstep_st hs
    have hP : P z.1 = true := by
      have h1 : P r.p = true := (List.mem_filter.mp hr).2
      rw [← hp]; exact h1
    rw [zrun_blockIn hcl n z hP] at hn
    exact zrun_total hcl ht htot n z hz hP hn

/-! ## 6. 層 -/

/-- 順位 k の中だけを回る規則に、片側のポテンシャルがある。 -/
def LevelDrift (ρ : ℕ → ℕ) (k : ℕ) (V : List Quint) : Prop :=
  ∃ φ : ℕ → ℤ, (∀ r ∈ V, ρ r.p = k → ρ r.q = k → φ r.q ≤ φ r.p + shift r.d) ∨
    (∀ r ∈ V, ρ r.p = k → ρ r.q = k → φ r.q ≤ φ r.p - shift r.d)

theorem LevelDrift.filter {ρ : ℕ → ℕ} {k : ℕ} {V : List Quint} (h : LevelDrift ρ k V)
    (P : Quint → Bool) : LevelDrift ρ k (V.filter P) := by
  obtain ⟨φ, h | h⟩ := h
  · exact ⟨φ, Or.inl fun r hr => h r (List.mem_filter.mp hr).1⟩
  · exact ⟨φ, Or.inr fun r hr => h r (List.mem_filter.mp hr).1⟩

/-- **層に分かれる表**（止まらない塊なし）: どの規則も順位を上げず、順位は n 未満で、どの層の中だけの規則にも
    片側のポテンシャルがあれば、停止は判定できる。 -/
theorem decOn_ranked {σ : Nat} (hσ : σ ≠ 0) {ρ : ℕ → ℕ} :
    ∀ (n : ℕ) (V : List Quint), Deterministic V → (∀ r ∈ V, r.t = 0 ∨ r.t = σ) →
      (∀ r ∈ V, ρ r.q ≤ ρ r.p) → (∀ r ∈ V, ρ r.p < n) →
      (∀ k, k < n → LevelDrift ρ k V) → DecOn σ V := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hn _
    obtain ⟨φ', W, hφ⟩ := hasDrift_of_le (tbl := V) (φ := fun _ => 0)
      (fun r hr => absurd (hn r hr) (Nat.not_lt_zero _))
    exact decOn_of_computablePred (zhalts_computable_right hφ)
  | succ n ih =>
    intro V hdet ht hρ hn hlev
    let P : Nat → Bool := fun q => decide (ρ q < n)
    have hcl : ∀ r ∈ V, P r.p = true → P r.q = true := by
      intro r hr hp
      have h1 : ρ r.p < n := of_decide_eq_true hp
      exact decide_eq_true (lt_of_le_of_lt (hρ r hr) h1)
    -- 下の層: 帰納法の仮定
    have HQ : DecOn σ (blockIn V P) := by
      refine ih (blockIn V P) (det_filter hdet _) (fun r hr => ht r (List.mem_filter.mp hr).1)
        (fun r hr => hρ r (List.mem_filter.mp hr).1) (fun r hr => ?_)
        (fun k hk => (hlev k (Nat.lt_succ_of_lt hk)).filter _)
      have h1 : P r.p = true := (List.mem_filter.mp hr).2
      exact of_decide_eq_true h1
    -- いちばん上の層: 片側のポテンシャル
    have HP : DecOn σ (blockOut V P) := by
      have htop : ∀ r ∈ blockOut V P, ρ r.p = n ∧ ρ r.q = n := by
        intro r hr
        obtain ⟨hV, hq⟩ := List.mem_filter.mp hr
        have h1 : ¬ ρ r.q < n := by
          intro hlt
          have h2 : P r.q = true := decide_eq_true hlt
          rw [h2] at hq
          exact Bool.false_ne_true hq
        have h3 := hρ r hV
        have h4 := hn r hV
        constructor <;> omega
      obtain ⟨φ, h | h⟩ := hlev n (Nat.lt_succ_self n)
      · obtain ⟨φ', W, hφ⟩ := hasDrift_of_le (tbl := blockOut V P) (φ := φ)
          (fun r hr => h r (List.mem_filter.mp hr).1 (htop r hr).1 (htop r hr).2)
        exact decOn_of_computablePred (zhalts_computable_right hφ)
      · obtain ⟨φ', W, hφ⟩ := hasDriftL_of_le (tbl := blockOut V P) (φ := φ)
          (fun r hr => h r (List.mem_filter.mp hr).1 (htop r hr).1 (htop r hr).2)
        exact decOn_of_computablePred (zhalts_computable_left hφ)
    exact decOn_two_block hdet hcl ht hσ HP HQ

/-- **層に分かれる表の停止は判定できる**: 決定的な表 V（書く記号は 0 と σ）に、閉じていて 0 と σ の両方の規則を持つ
    状態の集合 PI（空でもよい）があり、PI に入らない規則は順位 ρ を上げず、順位ごとに片側のポテンシャルがあれば、
    記号が 0 と σ だけの有限 ID からの停止は計算可能に判定できる。 -/
theorem decOn_strata {σ : Nat} (hσ : σ ≠ 0) {V : List Quint} {PI : Nat → Bool} {ρ : ℕ → ℕ} {n : ℕ}
    (hdet : Deterministic V) (ht : ∀ r ∈ V, r.t = 0 ∨ r.t = σ)
    (hcl : ∀ r ∈ V, PI r.p = true → PI r.q = true)
    (htot : ∀ q, PI q = true → (find? V q 0).isSome = true ∧ (find? V q σ).isSome = true)
    (hρ : ∀ r ∈ V, PI r.q = false → ρ r.q ≤ ρ r.p) (hn : ∀ r ∈ V, PI r.q = false → ρ r.p < n)
    (hlev : ∀ k, k < n → LevelDrift ρ k (blockOut V PI)) : DecOn σ V := by
  have hout : ∀ r ∈ blockOut V PI, r ∈ V ∧ PI r.q = false := by
    intro r hr
    obtain ⟨hV, hq⟩ := List.mem_filter.mp hr
    refine ⟨hV, ?_⟩
    cases h : PI r.q with
    | false => rfl
    | true => rw [h] at hq; exact absurd hq (by simp)
  have HP : DecOn σ (blockOut V PI) :=
    decOn_ranked hσ n (blockOut V PI) (det_filter hdet _) (fun r hr => ht r (hout r hr).1)
      (fun r hr => hρ r (hout r hr).1 (hout r hr).2) (fun r hr => hn r (hout r hr).1 (hout r hr).2) hlev
  exact decOn_two_block hdet hcl ht hσ HP (decOn_total hcl ht htot)

#print axioms decOn_two_block
#print axioms decOn_total
#print axioms decOn_ranked
#print axioms decOn_strata

end URTM.Strata
