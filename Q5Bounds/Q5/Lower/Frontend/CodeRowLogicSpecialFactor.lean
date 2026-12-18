import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialRead

/-! # Choosing the next modulus and product -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

private theorem mul (A : Base Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (sq : depth q ≤ 4000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, Pf Δ (number z) 512 → Pf Δ (prodF (g x) (g y) z) 0 →
        Pf Δ (rename g q) d) : Pf Γ q (max (2^227) d+100) := by
  refine pad (Values.pick (e:=24+d) Values.mulSize (A.facts.data.mulAt nx ny) sq ?_) (by omega)
  intro m Δ f e z nz p
  let P := prodF (f x) (f y) z
  have a := body (Force.comp e (Force.addContext Δ P)) z (pad (extra P nz) (by decide))
    (get List.mem_cons_self)
  exact a.inlineProof p

theorem pickFactor (A : Base Γ) (nr : Pf Γ (number r) 512) (nm : Pf Γ (number M) 512)
    (nj : Pf Γ (number j) 512) (sj : Pf Γ (successor r j) 0) (sq : depth q ≤ 4000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z D, Mod Δ (g M) (g r) (g j) z D → Pf Δ (number D) 512 →
        Pf Δ (rename g q) d) : Pf Γ q (max (2^227) d+500) := by
  refine pad (mul (d:=max 732 d+100) A nm nj sq ?_) (by omega)
  intro m Δ f e z nz p
  refine pad (Values.pickSucc (e:=24+d) (A.map e).facts.data nz
    (by rw [depth_rename]; exact sq) ?_) (by omega)
  intro k Θ g t D nd st
  rw [Line.rename_comp]
  let S := successor (g z) D
  let u := Force.comp t (Force.addContext Θ S)
  have v : Force.extend (g ∘ f) Γ (S::Θ) := Force.comp e u
  have hh : Mod (S::Θ) (g (f M)) (g (f r)) (g (f j)) (g z) D :=
    ⟨Values.num u (Values.num e nr),Values.succMap u (Values.succMap e sj),Unpair.prodMap u p,get List.mem_cons_self⟩
  have a := body v (g z) D hh (pad (extra S nd) (by decide))
  exact a.inlineProof st

theorem pickProduct (A : Base Γ) (nr : Pf Γ (number r) 512) (nm : Pf Γ (number M) 512)
    (nj : Pf Γ (number j) 512) (sj : Pf Γ (successor r j) 0) (nv : Pf Γ (number v) 512)
    (sq : depth q ≤ 4000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z D w, Mod Δ (g M) (g r) (g j) z D → Pf Δ (number w) 512 →
        Pf Δ (prodF D (g v) w) 0 → Pf Δ (rename g q) d) :
    Pf Γ q (max (2^227) d+1000) := by
  refine pad (pickFactor (d:=max (2^227) d+100) A nr nm nj sj sq ?_) (by omega)
  intro m Δ f e z D b nd
  refine mul (A.map e) nd (Values.num e nv) (by rw [depth_rename]; exact sq) ?_
  intro k Θ g t w nw p
  rw [Line.rename_comp]
  exact body (Force.comp e t) (g z) (g D) w (b.map t) nw p

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
