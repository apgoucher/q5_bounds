import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReader
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingIndex
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraWrite

/-! # Recovering the semantic field from a successful scan

Choose the label, the three arithmetic address pairs and the modulus
under a temporary denial of the field. Every extension transports
the coordinates of the scan together with this denial.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open MatrixEval (E)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open Logic.Special.Counter (Coordinate chooseLabel locate)
open Row.Unary.Subst.Finite (field fieldMap fieldBound Compressed)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j : Nat} {Γ : List (HF.Formula n)}
  {f : Fin m → Fin n} {x y z a w v U T D M l c : Fin n}
  {α β γ : E} {st : Trail.Stage B m}

theorem shiftCoord {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r}
    (src : Coordinate Γ st f α z) (e : Force.extend g Γ Δ) :
    Coordinate Δ st (g ∘ f) α (g z) := by
  constructor
  · intro _ _ _ i A C _ u h b y keep p s
    exact src.here (Force.comp e i) A u h b y
      (fun k => keep ((show Flag.Register st f _ _ from k).map g)) p s
  · intro _ _ _ i y
    exact src.under (Force.comp e i) y

theorem read (A : Base Γ) (data : Compressed Γ U T D a w l M v)
    (sc : AddSeed.Pf Γ (successor v c) 0) (hj : j ≤ 4)
    (rl : Flag.Register st f 2 l) (rc : Flag.Register st f 3 c) (rm : Flag.Register st f 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (nm : AddSeed.Pf Γ (number M) 512) (nz : AddSeed.Pf Γ (number z) 512)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (src : Pf Γ (st.view f (MatrixEval.Table.row j α β γ)) 0)
    (sm : depth (st.view f (MatrixEval.Table.row j α β γ)) ≤ 2^245) :
    Pf Γ (field j U T D a w z x y) (2^232+30000) := by
  let R := field j U T D a w z x y
  let P := R.imp .bot
  let i := Force.addContext Γ P
  have bad : Pf (P::Γ) .bot (2^232+1+15200+1500*j+1000) := by
    refine chooseLabel (j:=j) (Q:=.bot) (d:=2^232+1+15200) (A.map i) (by omega)
      (of_decide_eq_true rfl) ?_
    intro m Δ g e o no tag
    have t := Force.comp i e
    refine locate (d:=2^232+1) (A.map t) (DecoderArithmetic.Values.num t nm)
      (AddSeed.pad no (by decide)) (AddSeed.pad tag (by decide)) (DecoderArithmetic.Values.num t nz)
      (DecoderArithmetic.Values.num t nx) (DecoderArithmetic.Values.num t ny) ?_
    intro r Θ h b index d' y' s u B addr md
    have k := Force.comp e b
    have q := Force.comp i k
    have p := carry q src
    rw [Trail.Stage.view,Line.rename_comp] at p
    have hit := readEntry (st:=st) (f:=(h ∘ g) ∘ f) (A.map q) (data.map q)
      (DecoderArithmetic.Values.succMap q sc) hj addr md (rl.map _) (rc.map _) (rm.map _)
      (shiftCoord dz q) (shiftCoord aa q) (shiftCoord bb q) p
      (by rw [Trail.Stage.view,depth_rename] at sm ⊢; exact sm)
    have no := carry k (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P R at no
    rw [rename,fieldMap,rename] at no
    exact ap no hit
  have sz : depth R ≤ 196 := fieldBound ..
  change Pf Γ R _
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [P,price,Strong.K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
