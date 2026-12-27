/-
  停止の判定可能性の移送（全類の覆いの部品）。**手書き**。

  表 U の 2 記号の ID を、計算できる写像 φ で表 V の ID へ写す。φ が 1 歩と「端の空白を除いて」可換なら、
  V の停止が 2 記号の ID の上で判定できるとき、U の停止も判定できる。

    * `halts_sim_key`   : 模倣（端の空白を除いて可換）のもとで、止まる歩数が一致する
    * `decOn_of_sim`    : したがって `DecOn σ' V → DecOn σ U`
    * `decOn_of_look`   : 表引きが一致する 2 つの表（規則の並べ替えなど）
    * `decOn_rename`    : 状態名と記号の付け替え（付け替えた表引きの一致を仮定する。単射性は要らない）

  範囲: 一般の補題だけ。個々の機械や、4 状態 2 記号の全体については何も主張しない。
-/
import URTMMeta.Weighted

namespace URTM.Transfer
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted

/-- **模倣**: φ が 1 歩と鍵（端の空白と平行移動を除いた ID）の上で可換なら、各歩数 n について、鍵が φ z と同じ V の ID が
    n 歩のうちに止まることと、z が n 歩のうちに止まることは同値。 -/
theorem halts_sim_key {U V : List Quint} {σ σ' : Nat} (φ : ZID → ZID)
    (htU : ∀ r ∈ U, r.t = 0 ∨ r.t = σ) (htV : ∀ r ∈ V, r.t = 0 ∨ r.t = σ')
    (hdom : ∀ z, Sym2 σ z → Sym2 σ' (φ z))
    (hstep : ∀ z, Sym2 σ z → (zstep V (φ z)).map key = (zstep U z).map (fun w => key (φ w))) :
    ∀ n (z z' : ZID), Sym2 σ z → Sym2 σ' z' → key z' = key (φ z) →
      (zrun V n z' = none ↔ zrun U n z = none) := by
  intro n
  induction n with
  | zero => intro z z' _ _ _; simp [zrun]
  | succ n ih =>
    intro z z' hz hz' hk
    have h1 := zstep_key (U := V) hz' (hdom z hz) hk
    rw [hstep z hz] at h1
    simp only [zrun]
    cases hU : zstep U z with
    | none =>
      rw [hU] at h1
      cases hV : zstep V z' with
      | none => exact Iff.rfl
      | some w' => rw [hV] at h1; simp at h1
    | some w =>
      rw [hU] at h1
      cases hV : zstep V z' with
      | none => rw [hV] at h1; simp at h1
      | some w' =>
        rw [hV] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        exact ih w w' (zstep_sym2 htU hz hU) (zstep_sym2 htV hz' hV) h1

/-- **移送**: 計算できる模倣 φ があれば、V の停止の判定から U の停止の判定が得られる。 -/
theorem decOn_of_sim {U V : List Quint} {σ σ' : Nat} (φ : ZID → ZID) (hφ : Computable φ)
    (htU : ∀ r ∈ U, r.t = 0 ∨ r.t = σ) (htV : ∀ r ∈ V, r.t = 0 ∨ r.t = σ')
    (hdom : ∀ z, Sym2 σ z → Sym2 σ' (φ z))
    (hstep : ∀ z, Sym2 σ z → (zstep V (φ z)).map key = (zstep U z).map (fun w => key (φ w)))
    (h : DecOn σ' V) : DecOn σ U := by
  obtain ⟨f, hf, hfe⟩ := h
  refine ⟨fun z => f (φ z), hf.comp hφ, fun z hz => ?_⟩
  rw [← hfe (φ z) (hdom z hz)]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (halts_sim_key φ htU htV hdom hstep n z (φ z) hz (hdom z hz) rfl).mpr hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (halts_sim_key φ htU htV hdom hstep n z (φ z) hz (hdom z hz) rfl).mp hn⟩

/-- 表引きが一致する 2 つの表では、停止の判定可能性は同じ（規則の並べ替え、重複の除去など）。 -/
theorem decOn_of_look {U V : List Quint} {σ : Nat} (htU : ∀ r ∈ U, r.t = 0 ∨ r.t = σ)
    (htV : ∀ r ∈ V, r.t = 0 ∨ r.t = σ) (hl : ∀ q s, look V q s = look U q s) (h : DecOn σ V) :
    DecOn σ U := by
  refine decOn_of_sim id Computable.id htU htV (fun z hz => hz) (fun z _ => ?_) h
  show (zstep V z).map key = (zstep U z).map (fun w => key w)
  unfold zstep
  rw [hl]

/-! ## 状態名と記号の付け替え -/

/-- ID の付け替え（状態は f、記号は h）。 -/
def renZ (f h : Nat → Nat) (z : ZID) : ZID := (f z.1, z.2.1.map h, z.2.2.map h)

/-- 規則の右辺の付け替え。 -/
def renO (f h : Nat → Nat) (o : Nat × Nat × Nat) : Nat × Nat × Nat := (h o.1, o.2.1, f o.2.2)

theorem headD_map {h : Nat → Nat} (h0 : h 0 = 0) (l : List Nat) :
    (l.map h).headD 0 = h (l.headD 0) := by
  cases l with
  | nil => exact h0.symm
  | cons a l => rfl

theorem mv_ren {f h : Nat → Nat} (h0 : h 0 = 0) (o : Nat × Nat × Nat) (z : ZID) :
    mv (renO f h o) (renZ f h z) = renZ f h (mv o z) := by
  obtain ⟨st, L, R⟩ := z
  obtain ⟨t, d, q⟩ := o
  unfold mv renO renZ
  by_cases c0 : d = 0
  · simp [c0]
    cases L <;> simp [h0]
  · by_cases c1 : d = 1
    · simp [c1]
    · simp [c0, c1]

theorem sym2_ren {f h : Nat → Nat} {σ σ' : Nat} (h0 : h 0 = 0) (hσ : h σ = σ') {z : ZID}
    (hz : Sym2 σ z) : Sym2 σ' (renZ f h z) := by
  intro a ha
  have ha' : a ∈ (z.2.1 ++ z.2.2).map h := by
    simpa [renZ, List.map_append] using ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
  rcases hz b hb with e | e
  · left; rw [e, h0]
  · right; rw [e, hσ]

/-- **付け替え**: 状態を f、記号を h で付け替えた表引きが V の表引きに一致するなら（2 記号の範囲で）、V の停止の判定から
    U の停止の判定が得られる。 -/
theorem decOn_rename {U V : List Quint} {σ σ' : Nat} (f h : Nat → Nat) (hf : Primrec f)
    (hh : Primrec h) (h0 : h 0 = 0) (hσ : h σ = σ')
    (htU : ∀ r ∈ U, r.t = 0 ∨ r.t = σ) (htV : ∀ r ∈ V, r.t = 0 ∨ r.t = σ')
    (hlook : ∀ q s, (s = 0 ∨ s = σ) → look V (f q) (h s) = (look U q s).map (renO f h))
    (hd : DecOn σ' V) : DecOn σ U := by
  have hφ : Primrec (renZ f h) := by
    have zL := (Primrec.fst.comp Primrec.snd : Primrec fun z : ZID => z.2.1)
    have zR := (Primrec.snd.comp Primrec.snd : Primrec fun z : ZID => z.2.2)
    have g2 : Primrec₂ fun (_ : ZID) (x : Nat) => h x := (hh.comp Primrec.snd).to₂
    exact (Primrec.pair (hf.comp Primrec.fst)
      (Primrec.pair (Primrec.list_map zL g2) (Primrec.list_map zR g2))).of_eq fun _ => rfl
  refine decOn_of_sim (renZ f h) hφ.to_comp htU htV (fun z hz => sym2_ren h0 hσ hz)
    (fun z hz => ?_) hd
  have e : zstep V (renZ f h z) = (zstep U z).map (renZ f h) := by
    unfold zstep
    show (look V (f z.1) ((z.2.2.map h).headD 0)).map (fun o => mv o (renZ f h z)) = _
    rw [headD_map h0, hlook _ _ (sym2_head hz), Option.map_map, Option.map_map]
    cases look U z.1 (z.2.2.headD 0) with
    | none => rfl
    | some o => exact congrArg some (mv_ren h0 o z)
  rw [e, Option.map_map]
  rfl

end URTM.Transfer

#print axioms URTM.Transfer.decOn_of_sim
#print axioms URTM.Transfer.decOn_of_look
#print axioms URTM.Transfer.decOn_rename
