import Q5Bounds.Q5.Lower.Frontend.ForcingSignedBase
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedBinder
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedEntry

/-! Apply the two truth sets to the linked assignment of constant graphs. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc

private theorem readConstants {φ σ : Fin r → Fin n} {a : HF.Formula r}
    (b : Absolute.Box Γ U h) (pair : Order.pairLaw n ∈ Γ)
    (l : ∀ j, Pf Γ (.mem (σ j) U) (h+74))
    (rows : Rows Γ .const U σ φ) (t : Truth Γ U φ a R)
    (pt : Fin r) (small : depth a ≤ 1024) :
    Reading Γ (rel a U σ) (.mem (σ pt) R) 2200 (h+2^80) := by
  have c := b.grow (d:=h+74) (by omega)
  have rd (j) := constReads c pair (rows j) (l pt) (l j)
  have u := t (k:=h+74+2^16) (Force.sameContext Γ) (c.grow (by omega)) pair (σ pt) σ
    (Force.pad (l pt) (by omega)) (fun j => Force.pad (l j) (by omega)) rd
  exact u.grow (by omega) (by omega)

theorem runFrom (b : Build) : PointTransfer := by
  intro n r d h Γ e H U V a A pt small rr size σ τ lo links body
  have pay : 560 ≤ h := le_trans (by decide) a.tags.paid
  have live (j) : Pf Γ (.mem (τ j) V) (h+74) :=
    Force.pad (a.tags.graph.member (links j) a.linked (lo j)) (by omega)
  refine Force.pad (vector (d:=max h d + mass A * 2^34) a .const links ?_) (by omega)
  intro m Δ f j φ ψ link l v
  refine b (d:=d) (φ:=φ) (ψ:=ψ) (a.map j) A small (by omega) link ?_
  intro k Ξ g i R R' t x y
  have ji := Force.comp j i
  have scope := a.map ji
  refine body ji R R' t ?_ ?_
  · rw [relMap]
    exact readConstants scope.left scope.tags.pair (fun u => Force.pad (carry ji (lo u)) (by omega))
      (l.map i) x pt small
  · rw [relMap]
    exact readConstants scope.right scope.tags.pair (fun u => carry ji (live u))
      (v.map i) y pt small

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
