import Q5Bounds.Q5.Lower.Frontend.CodeSiteParseCompiled

/-! # The compiled common multiple law in the pre-parse context -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Probe.Logic.Finite (Common Nonzero existsCommon)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf get ap pad extra)
open Values (fit room carry bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open private DecoderArithmetic.Path.multipleMap from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

private def hit (l : Fin n) := ex (andF (number 0) (DecoderArithmetic.Path.multiple l.succ 0))

private theorem hitMap (f : Fin n → Fin m) (l : Fin n) :
    rename f (hit l) = hit (f l) := by
  rw [hit,Line.rename_ex,Line.rename_and,Line.rename_number,
    DecoderArithmetic.Path.multipleMap,hit]
  rfl

private theorem hitDepth (l : Fin n) : depth (hit l) ≤ 1000 := by
  have e := depth_rename (fun _ => l) (hit (0 : Fin 1))
  rw [hitMap] at e
  exact e.le.trans (by decide +kernel)

private theorem commonAt (A : Base Γ) (paid : Order.closed n (RawSeparate.sepF test) ∈ Γ)
    (nl : Pf Γ (number l) 512) : Pf Γ (hit l) (2^230+48) := by
  let N := number (0 : Fin (n+1))
  let W := andF (Nonzero 0) (Common l.succ 0)
  let P := andF N W
  let Δ := P :: Γ.map (rename Fin.succ)
  have e := bind Γ P
  have a : Pf Δ P 0 := get List.mem_cons_self
  have sm : depth W ≤ 230 := by
    have := Nonzero.size (0 : Fin (n+1))
    have := Common.size l.succ 0
    rw [show W = andF (Nonzero 0) (Common l.succ 0) by rfl,depth_and]
    omega
  have ps : price P ≤ AddSeed.K := fit (by
    rw [show P = andF N W by rfl,depth_and,show depth N = 19 by rfl];omega)
  have w := a.right ps
  have wr := fit (sm.trans (show 230 ≤ 4000 by decide))
  have b := packed (l:=l.succ) (M:=0) (A.map e) (w.left wr) (w.right wr)
  have k : Build Δ (hit l.succ) AddSeed.K 1968 := by
    apply Build.one (d:=1956) 0
    rw [Line.rename_and,Line.rename_number,DecoderArithmetic.Path.multipleMap]
    exact (done (a.left ps)).and (done b)
  have v := k (fit ((hitDepth ..).trans (by decide)))
  rw [← hitMap Fin.succ l] at v
  exact Deriv.exE (p:=P) (q:=hit l) (multiple A paid nl) v
    (room ((existsCommon.size ..).trans (by decide))) (room ((hitDepth ..).trans (by decide)))

theorem common (A : Base Γ) (paid : Order.closed n (RawSeparate.sepF test) ∈ Γ) :
    Pf Γ (Order.closed n DecoderArithmetic.Path.common) (2^231) := by
  let N := number (0 : Fin (n+1))
  let e := bind Γ N
  have h := commonAt (l:=0) (A.map e) (Values.closedMap e paid) (get List.mem_cons_self)
  change Pf Γ (rename Fin.elim0 (.all (.imp (number 0) (hit 0)))) _
  rw [rename,rename,Line.rename_number,hitMap]
  apply h.impI.allI.enlarge _ (by decide)
  have s := hitDepth (0 : Fin (n+1))
  simp only [N,price,depth,AddAdvance.numDepth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
