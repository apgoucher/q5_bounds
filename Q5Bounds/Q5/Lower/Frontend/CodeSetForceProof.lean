import Q5Bounds.Q5.Lower.Frontend.CodeSetForceSite
import Q5Bounds.Q5.Lower.Frontend.CodeSetPrice

/-! # Syntactic forcing of an open set deduction

The height available for already forced assumptions may grow when a
condition is strengthened. It stays independent of the source proof
height throughout the induction.
-/
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open GraphKit (depth depth_rename)

/-- The price of cutting in a forced premise at depth ≤ 2^246 fits below
this height, including when double negation is eliminated. -/
abbrev floorHeight : Nat := 6*2^250

/-- At depth at most 2^246 this covers T + 80 * depth + 80, leaving
room for a decoder deduction inside the original fact budget. -/
abbrev logicMin : Nat := 81*2^246

abbrev PersistAt (base : Nat) (cap : Nat := 2^246) : Prop :=
  ∀ {r n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ : Fin r → Fin n} {a : HF.Formula r} {h : Nat},
    Laws Γ w → depth a ≤ cap → Pf Γ (valid w p) T → Pf Γ (valid w q) T →
    Pf Γ (edge w q p) T → base ≤ h →
    Pf Γ (tr w p σ a) h → Pf Γ (tr w q σ a) (h+4)

abbrev DNEAt (base : Nat) (cap : Nat := 2^246) : Prop :=
  ∀ {r n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p : Fin n} {σ : Fin r → Fin n} {a : HF.Formula r} {h : Nat},
    Laws Γ w → depth a ≤ cap → Pf Γ (valid w p) T → base ≤ h →
    Pf Γ (tr w p σ (N (N a))) h → Pf Γ (tr w p σ a) (h+4)

structure Logic : Prop where
  persist : PersistAt floorHeight
  dne : DNEAt floorHeight

variable {m n r d h : Nat} {Δ : List (HF.Formula m)} {φ : HF.Formula m}
    {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n} {σ : Fin m → Fin n}

private theorem trRename {j : Nat} (f : Fin j → Fin m) (u : HF.Formula j) :
    tr w p σ (rename f u) = tr w p (σ ∘ f) u :=
  CodeInduction.Line.Ground.translateRename ..

private theorem small {cap : Nat} (bound : price φ ≤ 4*cap) : depth φ ≤ cap := by
  unfold price at bound
  omega

private theorem fits {cap : Nat} (size : cap ≤ B) (bound : depth φ ≤ cap) : depth φ ≤ B+4 :=
  bound.trans (size.trans (Nat.le_add_right B 4))

/-- A smaller depth bound allows both logical rules to start at a lower height. -/
theorem forceFromBound {base cap : Nat} (size : cap ≤ B) (enough : T+1 ≤ base)
    (persist : PersistAt base cap) (dne : DNEAt base cap)
    (a : Deriv Δ φ r d) (room : r ≤ 4*cap)
    (hyps : ∀ u ∈ Δ, depth u ≤ cap) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) h) (large : base ≤ h) :
    Pf Γ (tr w p σ φ) (h+20*d) := by
  induction a generalizing n h with
  | hyp i => exact facts _ i
  | @impI m Δ u v k e a ih =>
    have bound := small (max_le_iff.mp room).2
    have uDepth : depth u ≤ cap := by rw [depth] at bound; omega
    have ι := intoBelow Γ w p σ u
    have val := topValid Γ w p σ u
    have link := topEdge Γ w p σ u
    have newHyps : ∀ z ∈ u :: Δ, depth z ≤ cap := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact uDepth
      · exact hyps _ hz
    have body : ∀ z ∈ u :: Δ, Pf (below Γ w p σ u)
        (tr (w.map Fin.succ) 0 (Fin.succ ∘ σ) z) (h+4) := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact get List.mem_cons_self
      · exact persist (laws.map ι) (hyps _ hz) (carryValid ι validity)
          val link large (carryTr ι (facts _ hz))
    have inner := ih (max_le_iff.mp room).1 newHyps (laws.map ι) val
      (fun i => carry ι (names i)) body (by omega)
    exact pad (impI (fits size bound) inner) (by omega)
  | mp f x ih jh =>
    have ht : T+1 ≤ h := enough.trans large
    have bound := f.depth_rank hyps (max_le_iff.mp room).1
    have fn := ih (max_le_iff.mp room).1 hyps laws validity names facts large
    have arg := jh (max_le_iff.mp room).2 hyps laws validity names facts large
    exact pad (mp (fits size bound) fn (pad validity (by omega))
      (pad (self laws validity) (by omega)) arg) (by omega)
  | classical a ih =>
    have nn := ih (max_le_iff.mp room).1 hyps laws validity names facts large
    exact pad (dne laws (small (max_le_iff.mp room).2) validity
      (by omega) nn) (by omega)
  | @allI m Δ u k e a ih =>
    have ι := intoBinder Γ w
    let τ : Fin (m+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ σ)
    have live : ∀ i, Pf (binder Γ w) (named (w.map Fin.succ) (τ i)) T := by
      intro i
      refine Fin.cases (topName Γ w) ?_ i
      intro j
      exact carry ι (names j)
    have newHyps : ∀ z ∈ Δ.map (rename Fin.succ), depth z ≤ cap := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      rw [depth_rename]
      exact hyps _ hv
    have body : ∀ z ∈ Δ.map (rename Fin.succ), Pf (binder Γ w)
        (tr (w.map Fin.succ) p.succ τ z) h := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      rw [trRename]
      exact carryTr ι (facts _ hv)
    have inner := ih (max_le_iff.mp room).1 newHyps (laws.map ι)
      (carryValid ι validity) live body large
    exact pad (allI (fits size (small (max_le_iff.mp room).2)) inner) (by omega)
  | allE a i ih =>
    have ht : T ≤ h := (Nat.le_succ T).trans (enough.trans large)
    have fn := ih (max_le_iff.mp room).1 hyps laws validity names facts large
    rw [trRename,show σ ∘ atSlot i = Fin.cases (σ i) σ from
      funext (Fin.cases rfl fun _ => rfl)]
    exact pad (allE (fits size (small (max_le_iff.mp room).2)) fn (names i)) (by omega)
  | subst a f ih =>
    rw [trRename]
    refine ih room ?_ laws validity (fun i => names (f i)) ?_ large
    · intro z hz
      have t := hyps _ (List.mem_map_of_mem (f := rename f) hz)
      rwa [depth_rename] at t
    · intro z hz
      have t := facts _ (List.mem_map_of_mem (f := rename f) hz)
      rwa [trRename] at t
  | weaken a incl ih =>
    exact ih room (fun z hz => hyps _ (incl z hz)) laws validity names
      (fun z hz => facts _ (incl z hz)) large
  | enlarge a rk ht ih =>
    exact pad (ih (rk.trans room) hyps laws validity names facts large) (by omega)

/-- The original depth bound for the decoder and the progressive row. -/
theorem forceFromAt {base : Nat} (enough : T+1 ≤ base)
    (persist : PersistAt base) (dne : DNEAt base)
    (a : Deriv Δ φ r d) (room : r ≤ 4*2^246)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^246) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) h) (large : base ≤ h) :
    Pf Γ (tr w p σ φ) (h+20*d) :=
  forceFromBound (cap:=2^246) (by decide) enough persist dne
    a room hyps laws validity names facts large

theorem forceFrom (logic : Logic) (a : Deriv Δ φ r d) (room : r ≤ 4*2^246)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^246) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) h) (large : floorHeight ≤ h) :
    Pf Γ (tr w p σ φ) (h+20*d) :=
  forceFromAt (base:=floorHeight) (by decide) logic.persist logic.dne
    a room hyps laws validity names facts large

/-- At the original height, the progressive-row derivation is unchanged. -/
theorem force (logic : Logic) (a : Deriv Δ φ r d) (room : r ≤ 4*2^246)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^246) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) h) (large : 2^253 ≤ h) :
    Pf Γ (tr w p σ φ) (h+20*d) :=
  forceFrom logic a room hyps laws validity names facts (le_trans (by decide) large)

end Q5Bounds.Frontend.SetProof.Force
