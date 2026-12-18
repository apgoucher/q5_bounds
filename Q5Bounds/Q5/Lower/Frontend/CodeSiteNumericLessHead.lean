import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessCode
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectGuards
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableGraph
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccSlot
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryIntro

/-! # The variable selected by the new stack head, at displacement zero or one -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
open private withTrackAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTracked
variable {w' N' σ' i' : Fin n}

open Row.Rejection.Probe (literalNumber literalSizeAll)
open Source.Forcing.Arithmetic.Test (tagged)
open DecoderArithmetic
namespace Rebase

theorem cut {P Q : HF.Formula n} (h : Pf Γ P d) (sp : depth P ≤ 2000)
    (sq : depth Q ≤ 2000) (body : Pf (P::Γ) Q e) :
    Pf Γ Q (max (e+2) d+1) :=
  (h.cut body).enlarge (by simp only [price,depth,K];omega) le_rfl

theorem nextLit (A : Base Γ) (hk : k ≤ 1) (u : Pf Γ (numeralF x k) 0)
    (v : Pf Γ (numeralF y (k+1)) 0) : Pf Γ (successor x y) 73000 := by
  have sm := literalSizeAll y (k+1)
  rw [numeralF] at v sm
  refine pad (Row.Unary.Alignment.takeBoth (d:=72000) v (by omega)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ f h succ
  let P := HF.Formula.eq 0 x.succ
  let E := (A.map (Force.comp f (Force.addContext Δ P))).facts.data.basis.env
  have eq := Policy.sameLit (A.map f) (by omega) h (mapLit f u)
  have b := Unpair.shiftSucc (x:=0) (y:=x.succ) E
    (AddSeed.get List.mem_cons_self) (extra P succ).arithmetic
  exact pad ((b.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof eq) (by decide)

private theorem plusLeft (A : Base Γ) (hk : k ≤ 1) (w₀ : Pf Γ (numeralF w k) 0)
    (zero : Pf Γ (numeralF z 0) 0) : Pf Γ (plus z w w) (2^219+6000) := by
  rw [numeralF] at zero
  have nw := literalNumber A.facts (by omega : k ≤ 31) w₀.arithmetic
  have t := Unpair.sumZero A.facts.data.basis.env (AddSeed.pad nw (by omega)) zero.arithmetic
  let P := plus w z w
  have v := Row.MP.Ring.commute (x:=w) (y:=z) (z:=w)
    (A.map (Force.addContext Γ P)).facts (AddSeed.get List.mem_cons_self)
  exact (v.inlineProof t).enlarge (by decide) (by decide)

theorem headEmission (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a σ σ') 0) (fresh : Pf Γ (.mem σ' (s 2)) 0)
    (nN : Pf Γ (number N) 0) (sn : Pf Γ (successor N N') 0)
    (hk : k ≤ 1) (zero : Pf Γ (numeralF z 0) 0) (lit : Pf Γ (numeralF w k) 0)
    (tag : Pf Γ (pairF z w x) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ' N' w x a) (2^236+2^220) := by
  have nz := literalNumber B.basis.facts (by decide : 0 ≤ 31) zero.arithmetic
  let P := number z
  let i := Force.addContext Γ P
  let V := variableValue (s 2) (s 4) σ' z a
  have h := headValue (B.map i) add (extra P live) (extra P arg) (extra P ord)
    (extra P fresh) (z:=z) (get List.mem_cons_self) (extra P zero)
  have A := B.basis
  have m := Unpair.emptyBelow A.facts.data (Row.MP.Witness.Reach.Grow.comparisons A)
    (a:=z) (by have zz := zero; rw [numeralF] at zz; exact zz.arithmetic)
    nN.arithmetic sn.arithmetic
  have su := plusLeft A hk lit zero
  have tx := Row.Rejection.Gate.taggedAt (by decide : 0 ≤ 28) zero tag

  let M := HF.Formula.mem z N'
  let L := plus z w w
  let T := tagged 0 x w
  let j := Force.comp (Force.addContext (P::Γ) V) (Force.addContext _ M)
  let n := Force.comp j (Force.comp (Force.addContext _ L) (Force.addContext _ T))
  have v := variableEmission (i:=z) (w:=w) (N:=N') (x:=x) (u:=a) (j:=w)
    (B.map (Force.comp i n)) (fixed.map (Force.comp i n))
    (extra T (extra L (extra M (extra V (extra P fresh)))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have b := v.inlineProof (extra L (extra M (extra V (extra P tx))))
  have c := b.inlineProof (extra M (extra V (extra P su)))
  have t := c.inlineProof (extra V (extra P (m.enlarge (show AddSeed.K ≤ K by decide) le_rfl)))
  have s := cut h (by rw [valueSize]; decide) ((emissionSize ..).trans (by decide)) t
  exact pad (s.inlineProof (nz.enlarge (show AddSeed.K ≤ K by decide) le_rfl)) (by decide)
end Rebase

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
