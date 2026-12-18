import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateFunctional

/-! # Functionality of a live graph in the ambient universe

An entry in a live graph makes the ordered pair live. Descending through
the unordered pair inside it puts both coordinates in the region, so
the three guards on relative functionality hold for any two entries.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit)
open GraphKit (depth)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Q5Bounds.Choice.Relativize (rel)
open private parts bothMem from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGatePair
variable {n d : Nat} {Γ : List (HF.Formula n)} {x y z U R i a c : Fin n}

private theorem liveParts (b : Ground Γ U) (lz : Pf Γ (.mem z U) d)
    (p : Pf Γ (doubleton x y z) 48) :
    Pf Γ (andF (.mem x U) (.mem y U)) (d+354) := by
  let L := HF.Formula.mem z U
  have h := bothMem (b.map (Force.addContext Γ L)) (z:=z)
    (get List.mem_cons_self) (extra L p)
  exact (h.1.andI h.2 (of_decide_eq_true rfl)).inlineProof lz

private theorem liveCoordinates (b : Ground Γ U) (lz : Pf Γ (.mem z U) 174)
    (p : Pf Γ (ordered x y z) 24) :
    Pf Γ (andF (.mem x U) (.mem y U)) 1002 := by
  let P := parts x.succ.succ y.succ.succ z.succ.succ 1 0
  let V := ex P :: Γ.map (rename Fin.succ)
  let e := Force.comp (Strong.bind Γ (ex P)) (Strong.bind V P)
  let G := b.map e
  have q : Pf (P :: V.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have r := q.right (of_decide_eq_true rfl)
  have l := liveParts G (z:=z.succ.succ) (carry e lz) (r.right (of_decide_eq_true rfl))
  have m := liveParts G (l.right (of_decide_eq_true rfl)) (r.left (of_decide_eq_true rfl))
  have v : Pf V (ex P) 0 := get List.mem_cons_self
  have h := v.exE (q:=andF (.mem x.succ U.succ) (.mem y.succ U.succ)) m
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact p.exE (p:=ex P) (q:=andF (.mem x U) (.mem y U)) h
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem liveEntry (b : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (p : Pf Γ (entry R x y) 0) : Pf Γ (andF (.mem x U) (.mem y U)) 1050 := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 R.succ)
  let e := Strong.bind Γ P
  have q : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have l := lower (b.map e) (x:=R.succ) (carry e lR) (q.right (of_decide_eq_true rfl))
  have h := liveCoordinates (b.map e) l (q.left (of_decide_eq_true rfl))
  exact p.exE (p:=P) h (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem readInside (b : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (li : Pf Γ (.mem i U) 24) (la : Pf Γ (.mem a U) 24) (lc : Pf Γ (.mem c U) 24)
    (law : Pf Γ (rel ((entry R i a).imp ((entry R i c).imp (.eq a c))) U id) 9) :
    Pf Γ ((entry R i a).imp ((entry R i c).imp (.eq a c))) 615 := by
  let P := (entry R i a).imp ((entry R i c).imp (.eq a c))
  have m : Bi Γ P (rel P U id) K 614 :=
    (entryRead b lR li la).imp ((entryRead b lR li lc).imp (Bi.refl (.eq a c)))
  have sm : depth P ≤ 30 := by simp only [P,depth,AddSeed.entryDepth];decide
  have sz := relSize P U
  exact m.symm.use law (fit (by rw [depth];omega))

private theorem agreeOutside (b : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (law : Pf (.mem c U :: .mem a U :: .mem i U :: Γ)
      (rel ((entry R i a).imp ((entry R i c).imp (.eq a c))) U id) 9) :
    Pf Γ ((entry R i a).imp ((entry R i c).imp (.eq a c))) 3000 := by
  let W := HF.Formula.mem c U :: .mem a U :: .mem i U :: Γ
  let L := entry R i a
  let J := entry R i c
  let e := Force.comp (Force.addContext Γ (.mem i U)) (Force.comp
    (Force.addContext _ (.mem a U)) (Force.addContext _ (.mem c U)))
  have li : Pf W (.mem i U) 24 := get (.tail _ (.tail _ List.mem_cons_self))
  have la : Pf W (.mem a U) 24 := get (.tail _ List.mem_cons_self)
  have lc : Pf W (.mem c U) 24 := get List.mem_cons_self
  have t := readInside (b.map e) (R:=R) (carry e lR) li la lc law
  have q : Pf (J :: L :: Γ) L 0 := get (.tail _ List.mem_cons_self)
  have r : Pf (J :: L :: Γ) J 0 := get List.mem_cons_self
  let f := Force.comp (Force.addContext Γ L) (Force.addContext _ J)
  have l := liveEntry (b.map f) (R:=R) (x:=i) (y:=a) (carry f lR) q
  have u := liveEntry (b.map f) (R:=R) (x:=i) (y:=c) (carry f lR) r
  have h : Pf (J :: L :: Γ) (L.imp (J.imp (.eq a c))) (1074+615) := by
    apply t.supplyAll le_rfl
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact u.right (of_decide_eq_true rfl)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact l.right (of_decide_eq_true rfl)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact l.left (of_decide_eq_true rfl)
    exact get (.tail _ (.tail _ hp))
  exact (ap (ap h q) r).impI.impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem openGuard {P : HF.Formula (n+1)}
    (h : Pf Γ (.all (.imp (.mem 0 U.succ) P)) d) (s : depth P ≤ 1000) :
    Pf (.mem 0 U.succ :: Γ.map (rename Fin.succ)) P (d+3) := by
  have t := h.fresh.enlarge (max_le le_rfl (fit (by simp only [depth];omega))) le_rfl
  exact pad (ap (extra (.mem 0 U.succ) t) (get (d:=0) List.mem_cons_self)) (by omega)

theorem reverseFunctional (b : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (h : Pf Γ (rel (functional R) U id) 0) : Pf Γ (functional R) 65000 := by
  let P := (entry R.succ.succ.succ 2 1).imp ((entry R.succ.succ.succ 2 0).imp (.eq 1 0))
  have sm : depth P ≤ 30 := by simp only [P,depth,AddSeed.entryDepth];decide
  have sz : depth (rel P U.succ.succ.succ id) ≤ 60 :=
    (relSize P U.succ.succ.succ).trans (by omega)
  rw [functional,relBinder,relBinder,relBinder] at h
  have s := openGuard h (by simp only [depth];unfold P at sz;omega)
  have t := openGuard s (by simp only [depth];unfold P at sz;omega)
  have u := openGuard t (sz.trans (by decide))
  have fresh {m} (Δ : List (HF.Formula m)) : Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) :=
    fun _ i => List.mem_map_of_mem i
  let e := Force.comp (fresh Γ) (Force.comp (fresh _) (fresh _))
  have r := agreeOutside (i:=2) (a:=1) (c:=0) (R:=R.succ.succ.succ) (b.map e) (carry e lR) u
  exact r.allI.allI.allI.enlarge
    (by simp only [price,depth,AddSeed.entryDepth];unfold K;omega) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
end
