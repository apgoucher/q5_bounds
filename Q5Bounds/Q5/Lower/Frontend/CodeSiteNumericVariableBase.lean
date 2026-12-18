import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackMap
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBoundTag
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermUnique

/-! # Lookup at an arbitrary internal variable index

The code and the returned value may both be chosen by the assignment.
Opening a lookup keeps the tag and the table triple on that very code.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

structure Env (Γ : List (HF.Formula n)) (U T σ : Fin n) : Prop where
  base : Base Γ
  ground : Ground Γ U
  terms : Pf Γ (rename (two U T) Line.termsF) 8192
  live : Pf Γ (.mem σ U) 8192

theorem Env.map (C : Env Γ U T σ) (e : Force.extend f Γ Δ) :
    Env Δ (f U) (f T) (f σ) := by
  have a := carry e C.terms
  rw [Line.rename_comp, SetArithmetic.two_map] at a
  exact ⟨C.base.map e,C.ground.map e,a,carry e C.live⟩

theorem valueIntro (lx : Pf Γ (.mem x U) 3000) (nx : Pf Γ (number x) 3000)
    (tag : Pf Γ (tagged 0 x i) 3000) (t : Pf Γ (tripleF T x σ u) 3000) :
    Pf Γ (variableValue U T σ i u) 3200 := by
  have p : Fits Γ (variableValue U T σ i u) 3200 := by
    unfold variableValue someIn
    apply Fits.some x
    simp only [Line.rename_and,Line.rename_number,tagged,Line.rename_ex,Line.rename_num,
      Line.rename_pair,tripleMap,rename]
    exact ((done lx).and ((done nx).and ((done tag).and (done t)))).pad (by decide)
  exact p (by rw [valueSize];decide)

theorem withValue (v₀ : Pf Γ (variableValue U T σ i u) e) (sz : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, Pf Δ (number x) 512 → Pf Δ (tagged 0 x (f i)) 0 →
        Pf Δ (tripleF (f T) x (f σ) (f u)) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d e+800) := by
  let tag := tagged 0 (0 : Fin (n+1)) i.succ
  let t := tripleF T.succ 0 σ.succ u.succ
  let P := andF (.mem 0 U.succ) (andF (number 0) (andF tag t))
  let Δ := P :: Γ.map (rename Fin.succ)
  have szP : depth P ≤ 2000 := by
    have a : depth (ex P) = 158 := valueSize U T σ i u
    rw [depth_ex] at a
    omega
  obtain ⟨_,r,_,sr⟩ := Row.MP.parts (get (Γ:=Δ) (d:=0) List.mem_cons_self) szP
  obtain ⟨nx,s,_,ss⟩ := Row.MP.parts r sr
  obtain ⟨h,w,_⟩ := Row.MP.parts s ss
  have a := Force.comp (Force.addContext Δ tag) (Force.addContext (tag::Δ) t)
  have z := go (Force.comp (Strong.bind Γ P) a) 0 (extra t (extra tag (pad nx (by decide))))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have y := (z.inlineProof (extra tag w)).inlineProof h
  exact pad (v₀.exE (p:=P) (q:=Q) y (room (by rw [depth_ex]; omega))
    (room (by omega))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
