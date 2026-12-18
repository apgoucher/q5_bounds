import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericChildTerm
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion

/-! # Opening a term witness with one shared result for both clauses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.MP (sat satMap)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {π : Fin 6 → Fin n} {ν H S : Fin n}

open Source.Forcing.Decoder (four four_map)
open HistoryAgreement.Graph (Ground)

namespace Proof.Scan.Truth
variable {U D A : Fin n} {R : HF.Formula 5}

open Least (someIn)
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
variable {Q : HF.Formula n}

theorem withChild (sg : depth good ≤ 1000)
    (child : Pf Γ (someIn U (output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0)) 5200)
    (sz : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u, Pf Δ (.mem u (f U)) 0 → Pf Δ (number u) 0 →
      Pf Δ (total good (f U) (f T) (f σ) (f N) (f w) (f x) u) 0 →
      Pf Δ (emission (f H) (f U) (f T) (f D) (f σ) (f N) (f w) (f x) u) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+10000) := by
  let L := HF.Formula.mem 0 U.succ
  let N₀ := number (0 : Fin (n+1))
  let R := total good U.succ T.succ σ.succ N.succ w.succ x.succ 0
  let E := emission H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0
  let P := andF L (andF N₀ (andF R E))
  let Δ := P :: Γ.map (rename Fin.succ)
  have sm := outputSize sg H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0
  have sp : depth P ≤ 1300 := by
    change depth (andF L (output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0)) ≤ _
    rw [depth_and]
    simp only [L,depth]; omega
  have e := Force.comp (Strong.bind Γ P) (Force.comp (Force.addContext Δ L)
    (Force.comp (Force.addContext _ N₀) (Force.comp (Force.addContext _ R) (Force.addContext _ E))))
  have r := go e 0 (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have h : Pf Δ P 0 := get List.mem_cons_self
  obtain ⟨l,p,_,s⟩ := Row.MP.parts h (sp.trans (by decide))
  obtain ⟨u,p,_,s⟩ := Row.MP.parts p s
  obtain ⟨term,graph,_⟩ := Row.MP.parts p s
  have r' := r.inlineProof (extra R (extra N₀ (extra L graph)))
  have r'' := ((r'.inlineProof (extra N₀ (extra L term))).inlineProof (extra L u)).inlineProof l
  exact pad (child.exE (p:=P) (q:=Q) r'' (Strong.room (by rw [depth_ex];omega))
    (Strong.room (by omega))) (by omega)

end Proof.Scan.Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
