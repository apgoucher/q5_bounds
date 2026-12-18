import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTableMap
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailProof

/-! # Term totality when no recursive child exists

If the lookup has a unique live result, use it. Otherwise the
decoder returns an empty set already supplied by the region.
The decoder equation is specialised to each actual witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get extra ap pad fit room)
open GuardRewrite.Lookup (originalOnly originalOnlyDepth tripleDepth)
open HistoryAgreement.Graph (originalView originalViewDepth)
open DecoderLookup (child childDepth iffF iffDepth)
open Trail (Fits done)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private soleMap from Q5Bounds.Q5.Lower.Frontend.CodeRowTermTableMap

variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {p q : HF.Formula n} {U T i x σ : Fin n}

def hasChild (i : Fin n) := ex (rename (two i.succ 0) child)

theorem nextMap (f : Fin n → Fin m) (i : Fin n) :
    rename f (hasChild i) = hasChild (f i) := by
  rw [hasChild,Line.rename_ex,Line.rename_comp,SetArithmetic.two_map]
  rfl

private def hasOnly (U σ i : Fin n) := ex (originalOnly U.succ σ.succ i.succ 0)

private theorem hasOnlyMap (f : Fin n → Fin m) (U σ i : Fin n) :
    rename f (hasOnly U σ i) = hasOnly (f U) (f σ) (f i) := by
  rw [hasOnly,Line.rename_ex,soleMap]
  rfl

theorem termCases (s : depth p ≤ 500) (t : depth q ≤ 500)
    (yes : Pf (p :: Γ) q d) (no : Pf (p.imp .bot :: Γ) q e) :
    Pf Γ q (max d e+32) := by
  let v := q.imp .bot
  have k : Pf (v :: Γ) v 0 := get List.mem_cons_self
  have h := ((extra p k).mp (yes.weaken (Θ:=p :: v :: Γ) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    exact .tail _ (.tail _ hr)))).impI
  have bad := k.mp ((no.impI.weaken (Θ:=v :: Γ) (fun _ i => .tail _ i)).mp h)
  apply bad.impI.classical.enlarge
  · simp only [v,price,depth,Strong.K]
    omega
  · omega

def Accept (Γ : List (HF.Formula n)) (U T σ i : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x, Pf Δ (iffF (tripleF (f T) (f i) (f σ) x) (originalView (f U) (f σ) (f i) x)) (2^229)

theorem Accept.use {Δ : List (HF.Formula m)} {f : Fin n → Fin m} (can : Accept Γ U T σ i)
    (j : Force.extend f Γ Δ) (x : Fin m)
    (v : Fits Δ (originalView (f U) (f σ) (f i) x) d) :
    Pf Δ (total (f T) (f i) (f σ)) (max (2^229+24) d + 13) := by
  have s := originalViewDepth (f U) (f σ) (f i) x
  have r := (can j x).right (fit (by simp only [depth_and,depth,tripleDepth];omega))
  exact Deriv.exI (p:=tripleF (f T).succ (f i).succ (f σ).succ 0) x
    (ap r (v (s.trans (by decide)))) (of_decide_eq_true rfl)

private theorem noChild (can : Accept Γ U T σ i)
    (zero : Pf Γ (ex (andF (.mem 0 U.succ) (empty 0))) 8192)
    (none : Pf Γ ((hasChild i).imp .bot) 0) :
    Pf Γ (total T i σ) (2^229+200) := by
  let P := hasOnly U σ i
  have sp : depth P ≤ 500 := by unfold P hasOnly; rw [depth_ex,originalOnlyDepth];decide
  refine pad (termCases (d:=2^229+100) (e:=2^229+100) sp
    (by rw [totalSize];decide) ?_ ?_) (by decide)
  · let W := originalOnly U.succ σ.succ i.succ 0
    let Δ := W :: (P :: Γ).map (rename Fin.succ)
    have j := Force.comp (Force.addContext Γ P) (Strong.bind _ W)
    have w : Pf Δ W 0 := get List.mem_cons_self
    have b : Pf Δ (.mem 0 U.succ) 24 := w.left (fit ((originalOnlyDepth U.succ σ.succ i.succ 0).le.trans (by decide)))
    have c := Strong.carry j none
    rw [rename,nextMap] at c
    have t := can.use (d:=13+24+2+24) j 0
      ((done b).and (((done c).and ((done w).left _)).right _))
    have g : Pf (P :: Γ) P 0 := get List.mem_cons_self
    exact pad (g.exE (p:=W) (q:=total T i σ) t
      (room (sp.trans (by decide))) (room (by rw [totalSize];decide))) (by decide)
  · let N := P.imp .bot
    let W := andF (.mem 0 U.succ) (empty 0)
    let Δ := W :: (N :: Γ).map (rename Fin.succ)
    have j := Force.comp (Force.addContext Γ N) (Strong.bind _ W)
    have w : Pf Δ W 0 := get List.mem_cons_self
    have b : Pf Δ (.mem 0 U.succ) 24 := w.left (of_decide_eq_true rfl)
    have u : Pf Δ (empty 0) 24 := w.right (of_decide_eq_true rfl)
    have h : Pf (N :: Γ) ((hasOnly U σ i).imp .bot) 0 := get List.mem_cons_self
    have l := Strong.raise W h
    rw [rename,hasOnlyMap] at l
    have c := Strong.carry j none
    rw [rename,nextMap] at c
    have t := can.use (d:=24+24+2+24+2+24) j 0
      ((done b).and (((done c).and (((done u).and (done l)).right _)).right _))
    exact pad ((extra N zero).exE (p:=W) (q:=total T i σ) t
      (of_decide_eq_true rfl) (room (by rw [totalSize];decide))) (by decide)

theorem Accept.fallback (can : Accept Γ U T σ i)
    (zero : Pf Γ (ex (andF (.mem 0 U.succ) (empty 0))) 8192) :
    Pf ((hasChild i).imp .bot :: Γ) (total T i σ) (2^229+200) := by
  let N := (hasChild i).imp .bot
  have k := Force.addContext Γ N
  have r : Accept (N :: Γ) U T σ i := fun j => can (Force.comp k j)
  exact noChild r (extra N zero) (get List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
