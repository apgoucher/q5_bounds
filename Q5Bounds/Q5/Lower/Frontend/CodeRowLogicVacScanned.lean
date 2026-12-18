import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacScan

/-! # Constructing the negative comparison table for the two vacuity rules -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r M H J w h v s u B : Fin n}

open DecoderArithmetic.Values (closedMap)
open MP.Witness.Reach.Pure (Mod Div)
open Logic.Finite (Stage Bit)
open Strong (room)
open GraphKit (depth_rename)
open Source.Forcing.Decoder (four four_map)
open Special.Alignment (Address member memberSize code codeSize)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {form : Bool} {q : HF.Formula n}

open Special.Counter (Packet Span withSpan priceLimit absent)
open Special (Room querySlots transferCost Missing)
open DecoderArithmetic.Values (num)
open MatrixEval.RejectPath
open Trail (Fits Small)
variable {L Z w₀ h₀ : Fin n}

open Special.Counter (Length withLength)

private theorem assemble (run : Scan)
    (active : Force.extend f seeded Γ) (fees : Paid Γ additional)
    (path : Deleted Γ e (f 10) c (f (site 2)) (f (site 4)) (f (site 3)))
    (root : AddSeed.Pf Γ (number (f 10)) 0)
    (nz : AddSeed.Pf Γ (number e) 0) (zero : AddSeed.Pf Γ (empty e) 0)
    (reject : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s, AddSeed.Pf Δ (number s) 0 →
      Missing Δ (g ∘ f) 1 (g e) (g (f 10)) (g (f 10)) s →
      Pf Δ .bot (transferCost - 2^224)) :
    Pf Γ .bot (transferCost - 2^224+60000) := by
  have rn := AddSeed.pad root (show 0 ≤ 512 by decide)
  have z : AddSeed.Pf Γ (numeralF e 0) 24 := by
    rw [numeralF]
    exact AddSeed.pad zero (by decide)
  refine pad (withSpan (d:=transferCost - 2^224+50000) (lookupBase.map active)
    (AddSeed.pad nz (by decide)) z rn rn ?_) (by decide)
  intro m Δ g j r i x nr span
  have t := Force.comp active j
  refine pad (withLength (d:=transferCost - 2^224+38000) t nr ?_) (by decide)
  intro m' Θ u k l nl length
  have a := Force.comp t k
  have w := Force.comp j k
  refine pad (Vac.filter (q:=.bot) (d:=transferCost - 2^224)
    (lookupBase.map a) (decoderGround.map a) (fees.map w) (num k nr) nl
    ((u ∘ (g ∘ f)) (site 4)) ((u ∘ (g ∘ f)) (site 3)) (u (g e)) (u (g (f 10)))
    (u (g c)) (of_decide_eq_true rfl) ?_) (by unfold transferCost; decide)
  intro m'' Ξ v step s M V b packet nm nv nb sc table
  have h := Force.comp w step
  have h' := Force.comp k step
  have nr' := num h' nr
  have nz' := num h nz
  have data : FilterData Ξ (v ∘ (u ∘ (g ∘ f))) (v (u (g e))) (v (u i)) (v (u x))
      (v (u (g c))) (v (u r)) (v l) M V b :=
    ⟨Force.comp a step,fees.map h,nz',DecoderArithmetic.Values.carry h zero,
      span.map h',table,path.map h,nr',num step nl,nm,nv,nb,sc⟩
  exact reject h s packet.index (data.missing (length.map step) packet run)

theorem scanned (run : Scan) : DeletedCountertables additional k := by
  intro n Γ f active fees _ z x pos root nz ez no reject
  obtain ⟨c,path⟩ := pos.deletions no
  let X := number (f 10)
  let N := number z
  let E := empty z
  let Δ := E :: N :: X :: Γ
  have i := Force.comp (Force.addContext Γ X) (Force.comp (Force.addContext (X::Γ) N)
    (Force.addContext (N::X::Γ) E))
  have a : Pf Δ .bot (transferCost - 2^224+60000) := by
    refine assemble run (Force.comp active i) (fees.map i) (path.map i)
      (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
      (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self) ?_
    intro m Θ g h s ns miss
    exact reject (Force.comp i h) s ns miss
  exact pad (((a.inlineProof (extra N (extra X ez))).inlineProof (extra X nz)).inlineProof root)
    (by unfold transferCost; decide)

theorem stableOfScan (run : Scan) (hk : k = 2 ∨ k = 4) : Stable additional k :=
  fromDeleted hk (scanned run)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
