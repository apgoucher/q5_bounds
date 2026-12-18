import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundState

/-! # Image and candidate for a history at two regular stages

Project the table to the selector graph including the starting pair.
The mixed candidate keeps its prescribed cut. If all selectors are
secured, the starting pair witnesses that the candidate is below
the original condition. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Order.Compose (small ordOfReg)
open GroundRules (Ready Rule)
open Hierarchy.FirstHead (powerLaw)
open HeadForcing.Normal (ProductBound withProduct)
open GraphKit.Orders (cutF)
open Prepared.Bearing.HeadSite.Five.Mixing (spec specSize headCut mixRule)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (SiteAt)
open MixedHistory.Projected (Image Secures rule describes describesSize)
open private MixedHistory.Projected.separate
  from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortCandidate
open private Prepared.Bearing.HeadSite.Five.inRank
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private LowTag.projected LowTag.Cut.ofDiagonal from Q5Bounds.Q5.Lower.Frontend.CodeJointLow
variable {n m d : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {C R θ H b M G E v t B p z : Fin n} {laws : List Rule}

theorem withImage (h : Ready Γ laws) (paid : MixedHistory.Projected.rule ∈ laws) (Z : Region Γ w θ H b M)
    (pwr : Order.closed n powerLaw ∈ Γ) (C G v t : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B E, Image Δ (w.map f) (f C) (f G) (f v) (f t) B E → Pf Δ .bot d) :
    Pf Γ .bot (max 8 d+240) := by
  refine pad (withProduct (d:=max 8 d+48) C w.carrier Z.env.ground.equality Z.pair
    Z.un pwr ?_) (by omega)
  intro m Δ f k D rows
  let P := describes (f G).succ (f v).succ (f t).succ D.succ 0
  have j := Order.added P Δ
  have ans := go (comp k j) D.succ 0 ⟨ProductBound.map rows j,get List.mem_cons_self⟩
  have sz : depth (ex P) ≤ 430 := by
    have a : depth P ≤ 128 := describesSize ..
    rw [depth_ex]; omega
  exact (MixedHistory.Projected.separate (h.map k) paid (f G) (f v) (f t) D).exE
    (q:=.bot) ans (Order.room sz) (of_decide_eq_true rfl)

private theorem cut (Z : Region Γ w θ H b M) (S : SiteAt Γ C R θ)
    (vv : Pf Γ (.mem v C) 512) (h : Pf Γ (spec z M v C w.carrier θ E) 0) :
    Pf Γ (cutF z θ v) (2^158) := by
  let P := HF.Formula.mem v C
  let V := Order.Compose.level b M
  have i := comp (Force.addContext Γ P) (Force.addContext _ V)
  have a := Z.map i
  have lo := Prepared.Bearing.HeadSite.Five.inRank (D:=C) (s:=θ) (y:=v)
    (pad (S.map i).carrier (by decide)) (get (.tail _ List.mem_cons_self))
  have c := headCut a.env (ordOfReg a.lo.reg) (ordOfReg a.hi.reg)
    (pad a.lt (by decide)) (get List.mem_cons_self) (Order.extra V (Order.extra P h)) lo
  exact pad ((c.inlineProof (Order.extra P Z.hi.lev)).inlineProof vv) (by decide)

theorem withCandidate (ready : Ready Γ laws) (paid : mixRule ∈ laws)
    (Z : Region Γ w θ H b M) (S : SiteAt Γ C R θ)
    (vv : Pf Γ (.mem v C) 512) (E : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (spec z (f M) (f v) (f C) (f w.carrier) (f θ) (f E)) 0 →
        Pf Δ (cutF z (f θ) (f v)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^158)+64) := by
  let P := spec 0 M.succ v.succ C.succ w.carrier.succ θ.succ E.succ
  let D := cutF 0 θ.succ v.succ
  have i := Order.added P Γ
  have h : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have c := cut (z:=0) (E:=E.succ) (Z.map i) (S.map i) (carry i vv) h
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) D
  have z := go (comp i j) 0 (Order.extra D h) (get List.mem_cons_self)
  have ans := Greatest.Permutation.cite (Q:=.bot) c
    ((GraphKit.Orders.dep_cut ..).trans (by decide)) (of_decide_eq_true rfl) z
  have sz : depth (ex P) ≤ 430 := by
    have a : depth P ≤ 150 := specSize ..
    rw [depth_ex]; omega
  have sep := Prepared.Bearing.HeadSite.Five.Mixing.separate
    (ready _ paid) M v C w.carrier θ E
  exact pad (sep.exE (q:=.bot) ans (Order.room sz) (of_decide_eq_true rfl)) (by omega)

theorem first (t' : Image Γ w C G v t B E)
    (Z : Region Γ w θ H b M) (low : LowTag.Cut Γ t θ H p)
    (high : Force.Preorder Γ w) (vv : Pf Γ (.mem v C) 512)
    (vt : Pf Γ (Force.valid w t) 512) (vz : Pf Γ (Force.valid w z) 512)
    (cz : Pf Γ (cutF z θ v) 0) (ok : Secures Γ w C E z) :
    Pf Γ (edge w z t) (2^244) := by
  have l : LowTag.Cut Γ z θ H v :=
    ⟨Z.lo,⟨pad cz (by decide),small (GraphKit.Orders.dep_cut ..)⟩,low.incl⟩
  have proj := LowTag.Cut.ofDiagonal l Z.hi Z.lt (Z.upper.diagonal vz).pf
  unfold LowTag.projected at proj
  have u := proj.right
  have zv := Z.upper.write u.left.pf u.right.pf
  have zz := ap (high.refl z) vz
  have cv : Pf Γ (covers w z v t) (2^242) :=
    ok (Atoms.EqLogic.keep (fun _ h => h)) v t vv vt (t'.initial Z.pair vv vt)
  let P := covers w z v t
  have e := useCover (w:=w) (q:=z) (a:=v) (s:=t) (get (Γ:=P :: Γ) List.mem_cons_self)
    (Order.extra P vz) (Order.extra P zz) (Order.extra P zv)
  exact pad (e.inlineProof cv) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
end
