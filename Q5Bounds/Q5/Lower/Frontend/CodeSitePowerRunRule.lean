import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortBase

/-! # Induction on checked indices of a run

Fix the condition and the solution of dependent choice. Induct on a ground
index below the ordinal. The assertion says that at every check of this
index the solution forces every entry to satisfy the step test. The forced
implication quantifies over all refinements, so the induction hypothesis
continues to apply after deciding an entry.

To prove the assertion, read the restriction supplied by dependent choice.
Each earlier index can be refined to a check of a ground predecessor. Its
induction hypothesis gives the step for the whole solution, hence for the
restriction by inclusion of earlier entries. Thus the prefix test holds and
the transition must satisfy its positive clause. To transfer that step to
the whole solution, use totality of the restriction and functionality of the
solution to identify their entries at every predecessor. The same refinement
to ground representatives now gives the prefix test at the full length. -/

set_option pp.maxSteps 1500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid checkAt)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open Decide (carryCheck)
open HeadForcing.Dependent (Link History nextLaw)
open HeadForcing.Dependent.Transition (GoodAt StepAt prefixArgs prefixMap validStep validPrefix)
open HeadForcing.Dependent.Transition.Short (Rules linkSlots carryLink belowLink)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U B T D u v t x y z i j a b c I J p q r s κ σ X Y : Fin n}

open Measure.Pinned (targetSite)
open QuotientRows (Names)
open HeadForcing.Dependent (Link History Run nextLaw parts)
open HeadForcing.Dependent.Transition (GoodAt mapTable params)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (tr chainJoin)
open BoundedName (Table)
local notation "transition" => HeadForcing.Dependent.Transition.test

def GoodRun (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T},
    Query Ω Γ α θ H u β M t y σ C R κ p X D →
    Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T →
    ∀ v bound r s, Pf Γ (.mem v C) 512 → Pf Γ (entry R v p) (2^239+18) →
    Table Γ transition (params ⟨C,R,α 16⟩ κ X U B T D) bound r →
    Pf Γ (History ⟨C,R,α 16⟩ v κ X s) (2^240) →
    Pf Γ (tr v C R (Fin.cases s (three r X κ)) nextLaw) 0 →
    Pf Γ (GoodAt ⟨C,R,α 16⟩ v κ s U B T D) (2^247)

namespace RunProof

def row : HF.Formula 6 := .all (.imp (entry 2 1 0) validStep)

abbrev RowAt (w : Site n) (v I s U B T D : Fin n) :=
  tr v w.carrier w.order (prefixArgs I s U B T D) row

def claim (w : Site n) (v σ s U B T D i : Fin n) : HF.Formula n :=
  .imp (.mem i σ) (.all (.imp (checkAt 0 i.succ)
    (RowAt (w.map Fin.succ) v.succ 0 s.succ U.succ B.succ T.succ D.succ)))

theorem rowMap (f : Fin n → Fin m) : rename f (RowAt w v I s U B T D) =
    RowAt (w.map f) (f v) (f I) (f s) (f U) (f B) (f T) (f D) := by
  unfold RowAt tr
  rw [Hierarchy.FirstHead.renameAtomic,prefixMap]
  rfl

theorem claimMap (f : Fin n → Fin m) : rename f (claim w v σ s U B T D i) =
    claim (w.map f) (f v) (f σ) (f s) (f U) (f B) (f T) (f D) (f i) := by
  rw [claim,rename,rename,rename,rename,Decide.renCheck,rowMap]
  rfl

theorem rowSize (w : Site n) (v I s U B T D : Fin n) :
    depth (RowAt w v I s U B T D) ≤ 646 :=
  (Source.Forcing.Realize.Critical.forceDepth row v w.carrier w.order
    (prefixArgs I s U B T D)).trans (by decide +kernel)

theorem claimSize (w : Site n) (v σ s U B T D i : Fin n) :
    depth (claim w v σ s U B T D i) ≤ 650 := by
  have r := rowSize (w.map Fin.succ) v.succ 0 s.succ U.succ B.succ T.succ D.succ
  have c := Decide.checkDepth (0 : Fin (n+1)) i.succ
  simp only [claim,depth]
  omega

def predicate : HF.Formula 11 := claim ⟨1,2,3⟩ 4 5 6 7 8 9 10 0

end RunProof

def goodRunRule : GroundRules.Rule :=
  GroundRules.Rule.induct RunProof.predicate (by decide)
    ((RunProof.claimSize ..).trans (by decide))

namespace RunProof
open Line.Ground (inductionF progressiveF beforeF)

def earlier (w : Site n) (v σ s U B T D i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (claim (w.map Fin.succ) v.succ σ.succ
    s.succ U.succ B.succ T.succ D.succ 0))

theorem earlierMap (f : Fin n → Fin m) : rename f (earlier w v σ s U B T D i) =
    earlier (w.map f) (f v) (f σ) (f s) (f U) (f B) (f T) (f D) (f i) := by
  rw [earlier,rename,rename,rename,claimMap]
  rfl

theorem earlierSize (w : Site n) (v σ s U B T D i : Fin n) :
    depth (earlier w v σ s U B T D i) ≤ 652 := by
  have := claimSize (w.map Fin.succ) v.succ σ.succ s.succ U.succ B.succ T.succ D.succ 0
  simp only [earlier,depth]
  omega

def stage (w : Site n) (v σ s U B T D : Fin n) : HF.Formula n :=
  .all (.imp (earlier (w.map Fin.succ) v.succ σ.succ s.succ U.succ B.succ T.succ D.succ 0)
    (claim (w.map Fin.succ) v.succ σ.succ s.succ U.succ B.succ T.succ D.succ 0))

def complete (w : Site n) (v σ s U B T D : Fin n) : HF.Formula n :=
  .all (claim (w.map Fin.succ) v.succ σ.succ s.succ U.succ B.succ T.succ D.succ 0)

theorem ordinary (h : GroundRules.Ready Γ [goodRunRule]) (w : Site n) (v σ s U B T D : Fin n) :
    Pf Γ ((stage w v σ s U B T D).imp (complete w v σ s U B T D)) 20 := by
  let ρ : Fin 10 → Fin n := Fin.cases w.carrier (Fin.cases w.order (Fin.cases w.names
    (Fin.cases v (Fin.cases σ (Fin.cases s (Fin.cases U (three B T D)))))))
  have r := h.induct (P:=predicate) (a:=by decide)
    (s:=(claimSize ..).trans (by decide)) List.mem_cons_self ρ
  rw [Line.Ground.rename_induction,predicate,claimMap] at r
  unfold inductionF progressiveF beforeF at r
  rw [claimMap] at r
  exact r

abbrev work := 2^246 + 2^245 + 2^244

def Advance (Γ : List (HF.Formula n)) (w : Site n) (v σ s U B T D : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i I, Pf Δ (.mem i (f σ)) 0 → Pf Δ (checkAt I i) 0 →
      Pf Δ (earlier (w.map f) (f v) (f σ) (f s) (f U) (f B) (f T) (f D) i) 0 →
      Pf Δ (RowAt (w.map f) (f v) I (f s) (f U) (f B) (f T) (f D)) work

private theorem closeStage {P Q : HF.Formula (n+1)} {R S : HF.Formula (n+2)}
    (h : Pf (R :: (Q :: P :: Γ.map (rename Fin.succ)).map (rename Fin.succ)) S d)
    (a : depth P ≤ 652) (b : depth Q ≤ 1) (c : depth R ≤ 430) (l : depth S ≤ 646) :
    Pf Γ (.all (.imp P (.imp Q (.all (.imp R S))))) (d+14) := by
  apply h.impI.allI.impI.impI.allI.enlarge _ le_rfl
  simp only [price,depth,K]
  omega

theorem progress (h : Advance Γ w v σ s U B T D) :
    Pf Γ (stage w v σ s U B T D) (work+14) := by
  let E := earlier (w.map Fin.succ) v.succ σ.succ s.succ U.succ B.succ T.succ D.succ 0
  let L := HF.Formula.mem 0 σ.succ :: E :: Γ.map (rename Fin.succ)
  have a : Force.extend Fin.succ Γ L := fun _ g => .tail _ (.tail _ (List.mem_map_of_mem g))
  let J := checkAt 0 (1 : Fin (n+2)) :: L.map (rename Fin.succ)
  have b : Force.extend Fin.succ L J := fun _ g => .tail _ (List.mem_map_of_mem g)
  have old : Pf L E 0 := get (.tail _ List.mem_cons_self)
  have old' := carry b old
  unfold E at old'
  rw [earlierMap] at old'
  have y := h (comp a b) 1 0 (carry b (get List.mem_cons_self)) (get List.mem_cons_self) old'
  have sz := earlierSize (w.map Fin.succ) v.succ σ.succ s.succ U.succ B.succ T.succ D.succ 0
  have r := rowSize (w.map (Fin.succ ∘ Fin.succ)) v.succ.succ 0 s.succ.succ
    U.succ.succ B.succ.succ T.succ.succ D.succ.succ
  have c := Decide.checkDepth (0 : Fin (n+2)) 1
  exact closeStage (Γ:=Γ) (P:=E) (Q:=.mem 0 σ.succ)
    (R:=checkAt 0 (1 : Fin (n+2))) y sz (Nat.zero_le 1) c r

def Rows (Γ : List (HF.Formula n)) (w : Site n) (v i s U B T D : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ j J, Pf Δ (.mem j (f i)) 24 → Pf Δ (checkAt J j) 24 →
      Pf Δ (RowAt (w.map f) (f v) J (f s) (f U) (f B) (f T) (f D)) d

theorem useClaim (h : Pf Γ (claim w v σ s U B T D i) d)
    (hi : Pf Γ (.mem i σ) 54) (ci : Pf Γ (checkAt I i) 24) :
    Pf Γ (RowAt w v I s U B T D) (max d 54 + 4) := by
  have c := claimSize w v σ s U B T D i
  unfold claim at c h
  have r := ((ap h hi).allE I).enlarge
    (max_le le_rfl (by simp only [price,depth,K] at c ⊢; omega)) le_rfl
  rw [rename,Decide.renCheck,rowMap] at r
  exact pad (ap r ci) (by omega)

theorem before (o : Pf Γ (ordinalFormula σ) 24) (hi : Pf Γ (.mem i σ) 0)
    (old : Pf Γ (earlier w v σ s U B T D i) 0) : Rows Γ w v i s U B T D 72 := by
  intro l Ξ g a j J hj cj
  have h := carry a old
  rw [earlierMap] at h
  have size := earlierSize (w.map g) (g v) (g σ) (g s) (g U) (g B) (g T) (g D) (g i)
  unfold earlier at size h
  have r := (h.allE j).enlarge
    (max_le le_rfl (by simp only [price,depth,K] at size ⊢; omega)) le_rfl
  rw [rename,claimMap] at r
  have o' := carry a o
  rw [Order.Compose.renOrd] at o'
  exact pad (useClaim (ap r hj) (Order.Compose.trans o' (carry a hi) hj) cj) (by decide)

theorem induction (h : GroundRules.Ready Γ [goodRunRule]) (a : Advance Γ w v σ s U B T D) :
    Rows Γ w v σ s U B T D (work+32) := by
  have ok := ap (ordinary h w v σ s U B T D) (progress a)
  intro m Δ f b j J hj cj
  have t := carry b ok
  rw [complete,rename,claimMap] at t
  have c := claimSize ((w.map f).map Fin.succ) (f v).succ (f σ).succ (f s).succ
    (f U).succ (f B).succ (f T).succ (f D).succ 0
  change Pf Δ (complete (w.map f) (f v) (f σ) (f s) (f U) (f B) (f T) (f D)) _ at t
  unfold complete at t
  have r := (t.allE j).enlarge (max_le le_rfl (by simp only [price,depth,K]; omega)) le_rfl
  rw [claimMap] at r
  exact pad (useClaim r (pad hj (by decide)) cj) (by decide)

end RunProof
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
