import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackMap

/-! # Introducing the universal emission law at the translated assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open Row.MP (sat satMap)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k j : Nat} {Γ : List (HF.Formula n)} {ρ : Fin k → Fin n}
   {U T D H σ τ x y i z a N h p b w r u v : Fin n} {good : HF.Formula 1}

namespace Truth
open Least (someIn)

open Strong (Pf K fit pad get carry)
open Row.Rejection.Trail (Fits done)
private theorem graphIntro
    (lt : Pf Γ (.mem τ U) 0)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (.mem τ U) 0 → Pf Δ (number r) 0 → Pf Δ (number z) 0 →
      Pf Δ (number p) 0 → Pf Δ (number h) 0 → Pf Δ (pairF r z h) 0 →
      Pf Δ (entryF 0 H h x p) 0 → Pf Δ (Tracks U T σ τ N w r) 0 →
      Pf Δ (agreement U T D p τ z u) d) :
    Pf Γ (graphCase H U T D σ N w x u τ r z p h) (d+24) := by
  let Δ := Tracks U T σ τ N w r :: entryF 0 H h x p :: pairF r z h ::
    number h :: number p :: number z :: number r :: Γ
  have e : Force.extend id Γ Δ := fun q b =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (Force.sameContext Γ q b)))))))
  have a := go e (carry e lt)
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have sz := graphSize H U T D σ N w x u τ r z p h
  exact pad ((done a).imp.imp.imp.imp.imp.imp.imp (sz.trans (by decide))) (by omega)

private theorem closeEach {P : HF.Formula (n+1)} (sm : depth P ≤ 3500)
    (a : Pf (.mem 0 U.succ :: Γ.map (rename Fin.succ)) P d) :
    Pf Γ (each U P) (d+8) := by
  have h := (done a).imp.all
  exact pad (h (by rw [depth,depth,depth];omega)) (by omega)

theorem makeEmission
    (run : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ τ r z p h, Pf Δ (.mem τ (f U)) 0 → Pf Δ (number r) 0 → Pf Δ (number z) 0 →
      Pf Δ (number p) 0 → Pf Δ (number h) 0 → Pf Δ (pairF r z h) 0 →
      Pf Δ (entryF 0 (f H) h (f x) p) 0 →
      Pf Δ (Tracks (f U) (f T) (f σ) τ (f N) (f w) r) 0 →
      Pf Δ (agreement (f U) (f T) (f D) p τ z (f u)) d) :
    Pf Γ (emission H U T D σ N w x u) (d+256) := by
  let push {i : Nat} (L : List (HF.Formula i)) (s : Fin i) :=
    HF.Formula.mem 0 s.succ :: L.map (rename Fin.succ)
  have step {i : Nat} (L : List (HF.Formula i)) (s : Fin i) :
      Force.extend Fin.succ L (push L s) := Strong.bind _ _
  let l := push Γ U
  let m := push l U.succ
  let b := push m U.succ.succ
  let c := push b U.succ.succ.succ
  let e := push c U.succ.succ.succ.succ
  have ext := Force.comp (step l U.succ) (Force.comp (step m U.succ.succ)
    (Force.comp (step b U.succ.succ.succ) (step c U.succ.succ.succ.succ)))
  let f := shiftSlots n 5
  have side : Force.extend f Γ e := Force.comp (step Γ U) ext
  have low : Pf e (.mem 4 (f U)) 0 :=
    carry ext (get (p:=.mem 0 U.succ) List.mem_cons_self)
  have graph : Pf e (graphCase (f H) (f U) (f T) (f D) (f σ) (f N) (f w) (f x)
      (f u) 4 3 2 1 0) (d+24) := by
    apply graphIntro low
    intro Δ h
    exact run (Force.comp side h) 4 3 2 1 0
  have sz := graphSize (f H) (f U) (f T) (f D) (f σ) (f N) (f w) (f x) (f u)
    4 3 2 1 0
  have s := closeEach (Γ:=c) (U:=U.succ.succ.succ.succ) (sz.trans (by decide)) graph
  have t := closeEach (Γ:=b) (U:=U.succ.succ.succ) (by rw [eachDepth]; omega) s
  have j := closeEach (Γ:=m) (U:=U.succ.succ) (by simp only [eachDepth]; omega) t
  have k := closeEach (Γ:=l) (U:=U.succ) (by simp only [eachDepth]; omega) j
  have g := closeEach (Γ:=Γ) (U:=U) (by simp only [eachDepth]; omega) k
  exact pad g (by omega)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
