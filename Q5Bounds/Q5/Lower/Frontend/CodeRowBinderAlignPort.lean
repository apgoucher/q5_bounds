import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRelation
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailProof

/-! # Reducing the agreement of two ports to a single open lookup -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}

theorem portIntro {k l : Nat} (hk : k ≤ 28) (hl : l ≤ 28)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ a b x, Pf Δ (tagged k a (f i)) 0 → Pf Δ (tagged l b (f j)) 0 →
      Pf Δ (tripleF (f T) a (f s) x) 0 → Pf Δ (tripleF (f T) b (f t) x) d) :
    Pf Γ (port k l T s t i j) (d+18) := by
  let P := tagged k 1 i.succ.succ
  let Q := tagged l 0 j.succ.succ
  let H := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let X := tripleF T.succ.succ.succ 2 s.succ.succ.succ 0
  have e₁ : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have e₂ : Force.extend Fin.succ (Γ.map (rename Fin.succ)) H := fun _ h => List.mem_map_of_mem h
  have e := Force.comp e₁ e₂
  have m := Force.comp (Force.addContext H P) (Force.addContext (P::H) Q)
  have g := bind (Q::P::H) X
  have a : Pf (Q::P::H) P 0 := get (.tail _ List.mem_cons_self)
  have b : Pf (Q::P::H) Q 0 := get List.mem_cons_self
  have z := body (Force.comp e (Force.comp m g)) 2 1 0 (MP.Tag.mapTag (c:=1) (x:=i.succ.succ) g a)
    (MP.Tag.mapTag (c:=0) (x:=j.succ.succ) g b) (get List.mem_cons_self)
  have r : Fits Γ (port k l T s t i j) (d+18) := by
    apply Fits.all
    apply Fits.all
    apply Fits.imp
    apply Fits.imp
    apply Fits.all
    apply Fits.imp
    exact done z
  exact r ((portDepth hk hl ..).trans (by decide))

theorem freeIntro
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i j, Pf Δ (number j) 0 → Pf Δ (successor j i) 0 →
      Pf Δ (.mem i (f N)) 0 → Pf Δ (port 1 1 (f T) (f s) (f t) i j) d) :
    Pf Γ (oldFree T s t N) (d+14) := by
  let R := number (0 : Fin (n+1))
  let P := successor (1 : Fin (n+2)) 0
  let Q := HF.Formula.mem 0 N.succ.succ
  let H := R :: Γ.map (rename Fin.succ)
  have g := Force.comp (bind H P) (Force.addContext (P::H.map (rename Fin.succ)) Q)
  have x : Pf H R 0 := get List.mem_cons_self
  have v := body (Force.comp (bind Γ R) g) 0 1 (carry g x)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sm := matchSize N T N N s t
  simp only [matchAt,depth_and] at sm
  have small : depth (oldFree T s t N) ≤ 2^245 := by omega
  exact (Fits.all (Fits.imp (Fits.all (Fits.imp (Fits.imp (done v)))))) small

theorem headIntro
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i, Pf Δ (empty i) 0 → Pf Δ (port 1 0 (f T) (f s) (f t) i (f z)) d) :
    Pf Γ (oldHead T s t z) (d+6) := by
  have v := body (bind Γ (empty 0)) 0 (get List.mem_cons_self)
  have sm := matchSize z T z z s t
  simp only [matchAt,depth_and] at sm
  have small : depth (oldHead T s t z) ≤ 2^245 := by omega
  exact (Fits.all (Fits.imp (done v))) small

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
