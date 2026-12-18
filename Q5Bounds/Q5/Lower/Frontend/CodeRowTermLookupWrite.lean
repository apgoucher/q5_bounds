import Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTriple

/-! # Writing a verified decoder triple into the separated table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth)
open GuardRewrite.Lookup (tripleDepth)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {i s x U L v w : Fin n}
    {σ : Fin 4 → Fin n} {q : HF.Formula 7}

open HistoryAgreement.Graph (Ground within pairClosure)

private theorem withinSize (x y z : Fin n) : depth (within x y z) = 25 := by
  simp only [within,depth_ex,depth_and,depth,orderedDepth]
  rfl

private theorem pairIn (G : Ground Γ U) (hs : Pf Γ (.mem s U) 128)
    (hx : Pf Γ (.mem x U) 128) : Pf Γ (within U s x) 160 := by
  have r := G.closed
  have d : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and,Line.rename_and] at r d
  have f := r.right (fit (by omega))
  rw [depth_and] at d
  have p : Pf Γ (pairClosure U) 144 := f.right (fit (by omega))
  have h : Pf Γ ((HF.Formula.mem s U).imp
      (.all (.imp (.mem 0 U.succ) (within U.succ s.succ 0)))) 146 :=
    (p.allE s).enlarge (max_le le_rfl (fit (by simp only [depth,withinSize]; decide))) le_rfl
  have k : Pf Γ ((HF.Formula.mem x U).imp (within U s x)) 149 :=
    ((ap h hs).allE x).enlarge (max_le le_rfl (fit (by simp only [depth,withinSize]; decide))) le_rfl
  exact pad (ap k hx) (by decide)

private theorem putPoint (sm : depth q ≤ 500) (l : Pf Γ (Strong.law (tripleSelector q) U L σ) 0)
    (a : Pf Γ (ordered s x v) 24) (b : Pf Γ (ordered i v w) 24)
    (mw : Pf Γ (.mem w U) 24) (h : Pf Γ (payload q σ i s x) 0) :
    Pf Γ (.mem w L) 160 := by
  have y := a.andI h (fit (by simp only [depth_and,orderedDepth,payload,depth_rename]; omega))
  have t : Pf Γ (triplePoint q σ i s x v w) 72 :=
    b.andI y (fit ((triplePointSize sm ..).trans (by decide)))
  let E := triplePoint q (n:=9) (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)
    3 2 1 0 4
  let f : Fin 9 → Fin n :=
    Fin.cases v (Fin.cases x (Fin.cases s (Fin.cases i (Fin.cases w σ))))
  have small : depth E ≤ 550 := triplePointSize sm ..
  have r : Pf Γ (rename f E) 72 := by
    unfold E
    rw [triplePointMap]
    exact t
  have atW : Pf Γ (Strong.test (tripleSelector q) σ w) 120 := by
    have res := Prepared.closeBlock (r:=5) (m:=4) (f:=f) (u:=E) r
      (fit (by rw [Prepared.telescopeDepth]; omega))
    rw [show f ∘ Prepared.shiftSlots 5 4 = Fin.cases w σ from
      funext (Fin.cases rfl fun _ => rfl)] at res
    change Pf Γ (Strong.test (Prepared.telescope 5 4 E) σ w) 120 at res
    have eq : Prepared.telescope 5 4 E = tripleSelector q := rfl
    rw [eq] at res
    exact res
  have bound := Strong.rowSize (tripleSelectorSize sm) U.succ L.succ (Fin.succ ∘ σ) 0
  have u := (l.allE w).enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at u
  have law := u.right (fit ((Strong.rowSize (tripleSelectorSize sm) ..).trans (by decide)))
  exact pad (ap law (mw.andI atW
    (fit ((Strong.partSize (tripleSelectorSize sm) ..).trans (by decide))))) (by decide)

private theorem finishEntry (a : Pf Γ (ordered i v w) 24) (mem : Pf Γ (.mem w L) 160) :
    Pf Γ (entry L i v) 196 := by
  refine Deriv.exI (p:=andF (ordered i.succ v.succ 0) (.mem 0 L.succ))
    w ?_ (fit (by simp only [depth_ex,depth_and,depth,orderedDepth]; decide))
  rw [Line.rename_and,Order.renameOrdered,rename]
  exact a.andI mem (fit (by simp only [depth_and,depth,orderedDepth]; decide))

private theorem openWithin (b : Pf Γ (within U i v) 520)
    (u : Pf (andF (.mem 0 U.succ) (ordered i.succ v.succ 0) :: Γ.map (rename Fin.succ))
      (entry L.succ i.succ v.succ) 196) :
    Pf Γ (entry L i v) 568 := by
  refine b.exE (e:=196) (q:=entry L i v) ?_
    (room (by simp only [depth_ex,depth_and,depth,orderedDepth]; decide))
    (room (by simp only [entryDepth]; decide))
  rw [Order.renameEntry]
  exact u

private theorem atPair (G : Ground Γ U) (sm : depth q ≤ 500)
    (l : Pf Γ (Strong.law (tripleSelector q) U L σ) 0)
    (ni : Pf Γ (number i) 512) (mv : Pf Γ (.mem v U) 24)
    (a : Pf Γ (ordered s x v) 24) (h : Pf Γ (payload q σ i s x) 0) :
    Pf Γ (entry L i v) 568 := by
  let A := andF (.mem 0 U.succ) (ordered i.succ v.succ 0)
  let Θ := A :: Γ.map (rename Fin.succ)
  have r : Pf Θ A 0 := get List.mem_cons_self
  have y := Strong.raise A l
  have u := Strong.raise A h
  rw [Strong.renameLaw] at y
  rw [payloadMap] at u
  have small : price A ≤ Strong.K := fit (by simp only [A,depth_and,depth,orderedDepth]; decide)
  have z := r.right small
  have ra := Strong.raise A a
  rw [Order.renameOrdered] at ra
  have mem : Pf Θ (.mem 0 L.succ) 160 :=
    putPoint (s:=s.succ) (x:=x.succ) (v:=v.succ) (i:=i.succ) (w:=0) sm y ra z
      (r.left small) u
  have out := finishEntry (w:=0) (i:=i.succ) (v:=v.succ) (L:=L.succ) z mem
  have b := HistoryAgreement.Graph.close (x:=v) (i:=i) (U:=U) G.closed ni (pad mv (by decide))
  exact openWithin (L:=L) b out

private theorem finishTriple (a : Pf Γ (ordered s x v) 24) (mem : Pf Γ (entry L i v) 568) :
    Pf Γ (tripleF L i s x) 604 := by
  refine Deriv.exI (p:=andF (ordered s.succ x.succ 0) (entry L.succ i.succ 0))
    v ?_ (fit (by simp only [depth_ex,depth_and,orderedDepth,entryDepth]; decide))
  rw [Line.rename_and,Order.renameOrdered,Order.renameEntry]
  exact a.andI mem (fit (by simp only [depth_and,orderedDepth,entryDepth]; decide))

private theorem openTriple (b : Pf Γ (within U s x) 160)
    (u : Pf (andF (.mem 0 U.succ) (ordered s.succ x.succ 0) :: Γ.map (rename Fin.succ))
      (tripleF L.succ i.succ s.succ x.succ) 604) : Pf Γ (tripleF L i s x) 652 := by
  refine b.exE (q:=tripleF L i s x) (e:=604) ?_
    (room (by simp only [depth_ex,depth_and,depth,orderedDepth]; decide))
    (room (by simp only [tripleDepth]; decide))
  rw [tripleF,Line.rename_ex,Line.rename_and,Order.renameOrdered,Order.renameEntry]
  exact u

theorem writeTriple (G : Ground Γ U) (sm : depth q ≤ 500)
    (l : Pf Γ (Strong.law (tripleSelector q) U L σ) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128) (hx : Pf Γ (.mem x U) 128)
    (h : Pf Γ (payload q σ i s x) 0) : Pf Γ (tripleF L i s x) 652 := by
  let A := andF (.mem 0 U.succ) (ordered s.succ x.succ 0)
  let Θ := A :: Γ.map (rename Fin.succ)
  have r : Pf Θ A 0 := get List.mem_cons_self
  have y := Strong.raise A l
  have u := Strong.raise A h
  rw [Strong.renameLaw] at y
  rw [payloadMap] at u
  have small : price A ≤ Strong.K := fit (by simp only [A,depth_and,depth,orderedDepth]; decide)
  have z := r.right small
  have zn := Strong.raise A ni
  rw [Line.rename_number] at zn
  have mem : Pf Θ (entry L.succ i.succ 0) 568 :=
    atPair (s:=s.succ) (x:=x.succ) (v:=0) (i:=i.succ) (G.map (Strong.bind Γ A)) sm y zn
      (r.left small) z u
  exact openTriple (L:=L) (i:=i) (pairIn G hs hx) (finishTriple (v:=0) z mem)

theorem writeLookup (G : Ground Γ U)
    (law : Pf Γ (Strong.law DecoderLookup.lookupTest U L σ) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128) (hx : Pf Γ (.mem x U) 128)
    (h : Pf Γ (GuardRewrite.Lookup.raw s i x) 0) : Pf Γ (tripleF L i s x) 30000 := by
  rw [lookupSelector] at law
  rw [← lookupActual σ] at h
  exact pad (writeTriple G lookupPayloadSize law ni hs hx h) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
