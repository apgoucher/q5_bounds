import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateMeaning

/-! # Transfer of satisfaction through all four emitted binary connectives -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.Propositional (law)
open GuardRewrite (Bi)
open Source.Forcing.Decoder (four four_map)
variable {c W S A T : Fin n} {R : HF.Formula 5} {e : Nat}

open MatrixEval (E)
open Index.Emit (Value)
open private MatrixEval.RejectRoot.Numeric.Emit.low
  MatrixEval.RejectRoot.Numeric.Emit.arr
  MatrixEval.RejectRoot.Numeric.Emit.neg
  MatrixEval.RejectRoot.Numeric.Emit.conj
  MatrixEval.RejectRoot.Numeric.Emit.bi
  from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {α β : E} {P Q : HF.Formula n} {r : Fin n}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem Meaning.arrow (X : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (l : Meaning Γ U D σ η α P d) (r : Meaning Γ U D σ η β Q e) :
    Meaning Γ U D σ η (MatrixEval.RejectRoot.Numeric.Emit.arr α β) (P.imp Q) (max (2^233) (max d e)+1000) := by
  constructor
  intro m Δ g i b v s
  rw [depth] at s
  let c := max (2^233) (max d e)+100
  refine recoverMeaning (d:=c) (by rw [satDepth];decide) (by rw [depth_rename,depth];exact s) ?_
  intro Θ j k
  refine pad (Value.openBinary (d:=c+421) (op:=.pair)
    (α:=.lit 7) (β:=.bin .pair α β) (v.map j) ?_) (by omega)
  intro o Ξ f w t u lab tail outer
  refine tail.openBinary (d:=c+25) ?_
  intro o' Ψ h a x y vx vy inner
  let jp := Force.comp w a
  let z := Force.comp j jp
  let b₀ := Force.comp i z
  let pp := sat (h (f (g U))) (h (f (g D))) x (h (f (g σ)))
  let qq := sat (h (f (g U))) (h (f (g D))) y (h (f (g σ)))
  let head := sat (h (f (g U))) (h (f (g D))) (h (f b)) (h (f (g σ)))
  have tag : price (law head (pp.imp qq)) ≤ K := by
    simp only [head,pp,qq,law,depth_and,depth,price,satDepth,K];decide
  have pr := Row.MP.Tag.mapPair a (show Pf Ξ (pairF t u (f b)) 0 from outer)
  have fid : Pf Ψ (law head (pp.imp qq)) (2^233) :=
    Row.Rejection.Gate.binary (D:=h (f (g D))) 7 (by decide) (X.map b₀) (G.map b₀)
      (pad (carry b₀ live) (by decide))
      ((v.map z).num.enlarge (by decide) (by decide))
      (vx.num.enlarge (by decide) (by decide)) (vy.num.enlarge (by decide) (by decide))
      (lab.map a).val pr inner
  have ok := Bi.ofProofs (fid.left tag) (fid.right tag)
  have ll := l.read b₀ vx (by omega)
  have rr := r.read b₀ vy (by omega)
  apply k jp
  rw [satMap,Line.rename_comp,rename]
  exact (Gate.chain (by rw [satDepth];decide)
    (by simp only [pp,qq,depth,satDepth];decide)
    (by simp only [depth,depth_rename];omega) ok (ll.imp rr)).pad (by unfold c;omega)

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem gateSize (k : GateKind) (U D b p σ : Fin n) :
    depth (k.rel (sat U D b σ) (sat U D p σ)) ≤ 1000 := by
  cases k with
  | either =>
    change depth (((sat U D b σ).imp .bot).imp (sat U D p σ)) ≤ 1000
    rw [depth,depth,satDepth,satDepth,depth]; decide
  | _ => simp only [GateKind.rel,law,depth_and,depth,satDepth];decide

theorem Meaning.raise (l : Meaning Γ U D σ η α P d) (h : d ≤ e) :
    Meaning Γ U D σ η α P e := ⟨fun f _ v s => (l.read f v s).pad h⟩

theorem binaryStatus (X : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (k : GateKind)
    (v : Value Γ U η (MatrixEval.RejectRoot.Numeric.Emit.bi k.tag (.var 18) (.var 19)) y)
    (eq : Pf Γ (.eq y b) (2^228)) :
    Bi Γ (sat U D b σ) (k.rel (sat U D (η 18) σ) (sat U D (η 19) σ)) K (2^234) := by
  have f := Meaning.slot (η:=η) (σ:=σ) (U:=U) (D:=D) X 18
  have g := Meaning.slot (η:=η) (σ:=σ) (U:=U) (D:=D) X 19
  have r := Meaning.bottom (D:=D) (η:=η) X G live
  have app {α β P Q d e} (a : Meaning Γ U D σ η α P d)
      (b : Meaning Γ U D σ η β Q e) := Meaning.arrow X G live a b
  have build : Meaning Γ U D σ η
      (MatrixEval.RejectRoot.Numeric.Emit.bi k.tag (.var 18) (.var 19))
      (k.rel (sat U D (η 18) σ) (sat U D (η 19) σ)) (2^233+8000) := by
    cases k with
    | both => exact (app (app f (app g r)) r).raise (by decide)
    | either => exact (app (app f r) g).raise (by decide)
    | arrow => exact (app f g).raise (by decide)
    | iff => exact (app (app (app f g) (app (app g f) r)) r).raise (by decide)
  have sem := build.read (Force.sameContext Γ) v (gateSize ..)
  rw [renameId] at sem
  have link := satCong (D:=D) (U:=U) (σ:=σ) X (pad eq (by decide))
  exact (Gate.chain (by rw [satDepth];decide) (by rw [satDepth];decide)
    ((gateSize ..).trans (by decide)) link.symm sem).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

