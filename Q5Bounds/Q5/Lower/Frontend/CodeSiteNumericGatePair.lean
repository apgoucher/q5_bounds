import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateSquare

/-! # Ordered pairs and graph entries relativized to a live region

At an existential binder we prove that its ordinary matrix already
implies the extra guard. The matrix itself only needs to commute
with restriction in the presence of that guard. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open GraphKit (depth depth_rename depth_and depth_ex)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Q5Bounds.Choice.Relativize (rel)
open Row.Rejection.Trail.Native (casesAt)
namespace Arithmetic
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {g : Fin n → Fin m} {x y z w U R i j a b : Fin n} {A B : HF.Formula (n+1)}

theorem restrictEx (sa : depth A ≤ 1000) (sb : depth B ≤ 1000)
    (hit : Pf (A :: Γ.map (rename Fin.succ)) (.mem 0 U.succ) d)
    (h : Bi (.mem 0 U.succ :: Γ.map (rename Fin.succ)) A B K e) :
    Bi Γ (ex A) (Least.refuteAll U B) K (max d e+40) := by
  let L := HF.Formula.mem 0 U.succ
  let T := Γ.map (rename Fin.succ)
  let N := A.imp .bot
  have t : Bi T N (L.imp N) K (d+10) := by
    apply Bi.ofProofs
    · exact (get (Γ:=L::N::T) (d:=0) (p:=N) (.tail _ List.mem_cons_self)).impI.impI.enlarge
        (by simp only [price,K,N,L,depth];omega) (by omega)
    · have v := get (Γ:=A::(L.imp N)::T) (d:=0) (p:=L.imp N) (.tail _ List.mem_cons_self)
      have l : Pf (A::(L.imp N)::T) L d := hit.weaken (by
        intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact List.mem_cons_self
        exact .tail _ (.tail _ hr))
      have f := ap (ap v l) (get (d:=0) List.mem_cons_self)
      exact f.impI.impI.enlarge (by simp only [price,K,N,L,depth];omega) (by omega)
  have u := Gate.chain (by simp only [N,depth];omega) (by simp only [N,L,depth];omega)
    (by simp only [GuardRewrite.neg,depth];omega) t h.not.guard
  exact u.all.not.pad (by omega)

theorem lower (b : Ground Γ U) (p : Pf Γ (.mem x U) d) (k : Pf Γ (.mem y x) e) :
    Pf Γ (.mem y U) (d+e+150) := by
  let L := HF.Formula.mem x U
  have t := Row.Unary.Lookup.lower (b.map (Force.addContext Γ L)) (b:=x)
    (get List.mem_cons_self) (extra L k)
  exact pad (t.inlineProof p) (by omega)

private theorem orMember (b : Ground Γ U) (l : Pf Γ (.mem x U) d)
    (k : Pf Γ (.mem y U) d) (a : Pf Γ (orF (.eq w x) (.eq w y)) 0) :
    Pf Γ (.mem w U) (d+50) := by
  have move {v : Fin n} (t : Pf Γ (.mem v U) d) :
      Pf (.eq w v :: Γ) (.mem w U) (d+26) := by
    have E := b.site.eq.push (.eq w v)
    have eq := Order.AtRank.symm (k:=K) (by decide) E (get (d:=0) List.mem_cons_self)
    exact pad (ap (Order.AtRank.mem (by decide) E eq
      (Order.AtRank.refl (by decide) E U)) (extra _ t)) (by omega)
  exact casesAt a (of_decide_eq_true rfl) (of_decide_eq_true rfl) (move l) (move k)

private def relPair (U x y z : Fin n) := rel (doubleton x y z) U id

theorem pair (b : Ground Γ U) (l : Pf Γ (.mem x U) 24)
    (k : Pf Γ (.mem y U) 24) (m : Pf Γ (.mem z U) 24) :
    Bi Γ (doubleton x y z) (relPair U x y z) K 300 := by
  let P := HF.Formula.mem 0 z.succ
  let Q := orF (HF.Formula.eq 0 x.succ) (.eq 0 y.succ)
  let G := HF.Formula.mem 0 U.succ
  let W := andF (P.imp Q) (Q.imp P)
  let R := HF.Formula.all (G.imp W)
  let D := HF.Formula.all W
  apply Bi.ofProofs
  · have t : Pf (D :: Γ) D 0 := get List.mem_cons_self
    have u : Pf ((D :: Γ).map (rename Fin.succ)) W 2 :=
      t.fresh.enlarge (of_decide_eq_true rfl) le_rfl
    exact (extra G u).impI.allI.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · let Λ := (R :: Γ).map (rename Fin.succ)
    have t : Pf (R :: Γ) R 0 := get List.mem_cons_self
    have u : Pf Λ (G.imp W) 2 := t.fresh.enlarge (of_decide_eq_true rfl) le_rfl
    have i (A : HF.Formula (n+1)) : Force.extend Fin.succ Γ (A :: Λ) :=
      fun _ hv => .tail _ (.tail _ (List.mem_map_of_mem hv))
    have p := lower (x:=z.succ) (y:=0) (e:=0)
      (b.map (i P)) (carry (i P) m) (get List.mem_cons_self)
    have q := orMember (x:=x.succ) (y:=y.succ) (w:=0) (b.map (i Q)) (carry (i Q) l)
      (carry (i Q) k) (get List.mem_cons_self)
    have a := ap ((ap (extra P u) p).left (of_decide_eq_true rfl))
      (get (d:=0) List.mem_cons_self)
    have c := ap ((ap (extra Q u) q).right (of_decide_eq_true rfl))
      (get (d:=0) List.mem_cons_self)
    have a' : Pf Λ (P.imp Q) 210 := a.impI.enlarge (of_decide_eq_true rfl) (by decide)
    have c' : Pf Λ (Q.imp P) 210 := c.impI.enlarge (of_decide_eq_true rfl) (by decide)
    have w := a'.andI c' (of_decide_eq_true rfl)
    exact w.allI.impI.enlarge (of_decide_eq_true rfl) (by decide)

private def parts (x y z s t : Fin n) :=
  andF (doubleton x x s) (andF (doubleton x y t) (doubleton s t z))

private def partsAt (U x y z s t : Fin n) :=
  andF (relPair U x x s) (andF (relPair U x y t) (relPair U s t z))

private theorem bothMem (b : Ground Γ U) (mz : Pf Γ (.mem z U) 24)
    (q : Pf Γ (doubleton x y z) 48) :
    Pf Γ (.mem x U) 330 ∧ Pf Γ (.mem y U) 330 := by
  let L := doubleton x y z
  have j := Force.addContext Γ L
  have v : AddSeed.Pf (L::Γ) L 48 := AddSeed.get List.mem_cons_self
  have h := b.env.push L
  have a := (h.leftMem (x:=x) (y:=y) (z:=z) v).enlarge (show AddSeed.K ≤ K by decide) le_rfl
  have c := (h.rightMem (x:=x) (y:=y) (z:=z) v).enlarge (show AddSeed.K ≤ K by decide) le_rfl
  exact ⟨pad ((lower (b.map j) (extra L mz) a).inlineProof q) (by decide),
    pad ((lower (b.map j) (extra L mz) c).inlineProof q) (by decide)⟩

theorem orderedRead (b : Ground Γ U) (mx : Pf Γ (.mem x U) 24)
    (my : Pf Γ (.mem y U) 24) (mz : Pf Γ (.mem z U) 24) :
    Bi Γ (ordered x y z) (rel (ordered x y z) U id) K 500 := by
  let P := parts x.succ.succ y.succ.succ z.succ.succ 1 0
  let Q := partsAt U.succ.succ x.succ.succ y.succ.succ z.succ.succ 1 0
  let L := HF.Formula.mem 0 U.succ
  let M := HF.Formula.mem 0 U.succ.succ
  let H := L::Γ.map (rename Fin.succ)
  have l := Strong.bind Γ L
  have endMem {Δ : List (HF.Formula (n+2))} (e : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ)
      (v : Pf Δ P 0) :
      Pf Δ (.mem 1 U.succ.succ) 330 ∧ Pf Δ M 330 :=
    bothMem (b.map e) (carry e mz)
      ((v.right (of_decide_eq_true rfl)).right (of_decide_eq_true rfl))
  refine Bi.pad (restrictEx (A:=ex P) (B:=Least.refuteAll U.succ Q)
    (d:=378) (e:=390) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_ ?_) (by decide)
  · have e := Force.comp (Strong.bind Γ (ex P))
      (Strong.bind (ex P :: Γ.map (rename Fin.succ)) P)
    have m : Pf (ex P :: Γ.map (rename Fin.succ)) (ex P) 0 := get List.mem_cons_self
    exact m.exE (q:=L) (endMem e (get List.mem_cons_self)).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · refine Bi.pad (restrictEx (A:=P) (B:=Q) (d:=330) (e:=338)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_ ?_) (by decide)
    · exact (endMem (Force.comp l (Strong.bind H P)) (get List.mem_cons_self)).2
    · let j := Strong.bind H M
      let e := Force.comp l j
      have s : Pf (M::H.map (rename Fin.succ)) (.mem 1 U.succ.succ) 24 :=
        get (.tail _ List.mem_cons_self)
      have t : Pf (M::H.map (rename Fin.succ)) M 24 := get List.mem_cons_self
      have c := b.map e
      exact (pair c (carry e mx) (carry e mx) s).and
        ((pair c (carry e mx) (carry e my) t).and (pair c s t (carry e mz)))

end Arithmetic

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

