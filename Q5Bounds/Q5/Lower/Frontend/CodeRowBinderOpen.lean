import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderFields
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderHeader

/-! # Exposing the witnesses of a generalisation report

The row header fixes the current formula. The parent and child decompositions
leave two numerical pair codes to open. Carry the earlier decompositions
through both openings so that all the witnesses are usable together.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Strong (Pf pad get)
open GraphKit (depth depth_and)
open SetArithmetic (rename)
open MP.Witness (fork into)
open MP.Witness.Mismatch (index indexMap short)
open Prepared (shiftSlots)
variable {n h : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {a v t y s w j r z : Fin n}

theorem withParts (e : Force.extend f seeded Γ) (num : AddSeed.Pf Γ (number z) 48)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ i j, Parts Δ i j (g z) → Pf Δ .bot h) :
    Pf Γ .bot (max (2^226) (h+96)+3) := by
  let u := DecoderArithmetic.components (1 : Fin (n+2)) 0 (shiftSlots n 2 z)
  have a : Pf Γ (Prepared.telescope n 2 u) (2^226) :=
    lookupSplitAt e (num.enlarge (by decide) (by decide))
  have sm : price (Prepared.telescope n 2 u)+64 ≤ Strong.K := by
    change price (DecoderArithmetic.Unpair.hit z)+64 ≤ Strong.K
    rw [price,DecoderArithmetic.Unpair.hitDepth]
    decide
  exact Prepared.openBlock (v:=.bot) a
    (use (into Γ z) 1 0 (Parts.atFork Γ z)) sm (of_decide_eq_true rfl)

/-- The right component of the header is the current formula. Its
number guard comes from the active row, independently of the header. -/
theorem withHeader (hdr : Pf Γ (index v a) (2^229)) (na : Pf Γ (number a) 512)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ c, Parts Δ c (g a) (g v) → Pf Δ .bot h) :
    Pf Γ .bot (max (2^229) (512+h)+48) := by
  let U := andF (number 0) (pairF 0 a.succ v.succ)
  let Θ := U :: Γ.map (rename Fin.succ)
  let N := number a.succ
  have k := Strong.bind Γ U
  have t : AddSeed.Pf (N :: Θ) U 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have sm : price U ≤ AddSeed.K := by
    simp only [U,price,depth_and,MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have c : Parts (N :: Θ) 0 a.succ v.succ :=
    ⟨AddSeed.pad (t.left sm) (by decide),AddSeed.get List.mem_cons_self,
      AddSeed.pad (t.right sm) (by decide)⟩
  have b := use (Force.comp k (Force.addContext Θ N)) 0 c
  exact hdr.exE (p:=U) (q:=.bot) (b.inlineProof (MP.numMap k na))
    (Strong.room ((short ..).trans (by decide))) (of_decide_eq_true rfl)

theorem openFields (e : Force.extend f seeded Γ)
    (parent : Parts Γ t y (f 10)) (top : Parts Γ s w (f 4)) (child : Parts Γ j r s)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ c u d b p,
      Fields Δ (g (f 6)) (g (f 4)) c (g (f 10)) (g t) (g y) u d (g j) b
        (g r) (g s) p (g w) → Pf Δ .bot (2^242)) : Pf Γ .bot (2^242+2^231) := by
  have hd := Strong.carry e decoderHeader
  rw [indexMap] at hd
  refine pad (withHeader (h:=2^242+1000) hd (MP.numMap e rootNum) ?_) (by decide)
  intro m Δ g k c header
  refine pad (withParts (h:=2^242+500) (Force.comp e k) (parent.map k).right ?_) (by decide)
  intro l Θ i a u d body
  have j₀ := Force.comp k a
  refine pad (withParts (h:=2^242) (Force.comp e j₀) (child.map j₀).right ?_) (by decide)
  intro p Ω b q x z inner
  have all := Force.comp j₀ q
  exact use all (b (i c)) (b u) (b d) x z ⟨header.map (Force.comp a q),
    parent.map all,body.map q,child.map all,inner,top.map all⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
