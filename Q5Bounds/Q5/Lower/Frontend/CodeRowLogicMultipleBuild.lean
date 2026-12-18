import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleInduct
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleAt

/-! # Reading the product induction at the length of the entire table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open HistoryAgreement.Graph (Ground)
variable {U H r : Fin n}

theorem product.openAt (h : Strong.Pf Γ (product l M H r) e) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ v, Pf Δ (number v) 0 → Pf Δ (Stage (g l) (g M) (g H) (g r) v) 0 →
        Strong.Pf Δ (rename g q) d) :
    Strong.Pf Γ q (max d e + 100) := by
  let N := number (0 : Fin (n+1))
  let S := Stage l.succ M.succ H.succ r.succ 0
  let P := andF N S
  let Δ := P :: Γ.map (rename Fin.succ)
  have a := Force.comp (Strong.bind Γ P)
    (Force.comp (Force.addContext Δ N) (Force.addContext (N::Δ) S))
  have b := body a 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have u : Strong.Pf Δ P 0 := Strong.get List.mem_cons_self
  have t : depth S ≤ 200 := Stage.size ..
  have bP : depth P ≤ 210 := by
    rw [show P = andF N S by rfl,depth_and,show depth N = 19 by rfl]
    omega
  have pc := Strong.fit (bP.trans (show 210 ≤ 4000 by decide))
  have w := (b.inlineProof (Strong.extra N (u.right pc))).inlineProof (u.left pc)
  exact Strong.pad (h.exE (p:=P) (q:=q) w
    (Strong.room ((product.size ..).trans (by decide)))
    (by unfold price Strong.K; omega)) (by omega)

theorem buildOf (next : NextProduct) (A : Base Γ) (G : Ground Γ U)
    (pay₁ : Order.closed n (RawSeparate.sepF multipleTest) ∈ Γ)
    (pay₂ : Order.closed n (RawSeparate.sepF productTest) ∈ Γ)
    (nl : Pf Γ (number l) 512) (H : Fin n) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M v, Pf Δ (number M) 0 → Pf Δ (number v) 0 →
        Pf Δ (Stage (f l) M (f H) (f l) v) 0 → Strong.Pf Δ (rename f q) d) :
    Strong.Pf Γ q (max d (2^232+2^230)+10000) := by
  refine Strong.pad (multipleAt (d:=max d (2^232+2^229+2000000)+100) A G pay₁
    (nl.enlarge (by decide) le_rfl) sq ?_) (by omega)
  intro m Δ f a M z nm _ pos common
  have h := checkedInductionOf next (A.map a) (G.map a) (Values.closedMap a pay₂)
    (Values.num a nl) (pad nm (by decide)) common pos (f H) (f l)
    ((Values.num a nl).enlarge (by decide) le_rfl)
  refine product.openAt (d:=d) h (by rw [depth_rename]; exact sq) ?_
  intro l' Θ g e v nv table
  rw [Line.rename_comp]
  exact body (Force.comp a e) (g M) v (Values.num e nm) nv table

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
