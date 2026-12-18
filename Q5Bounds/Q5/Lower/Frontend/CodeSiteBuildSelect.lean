import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedBase

/-! # Distinguishing the header from the ordinary diagram

A numerical key lies in U. If it were U itself, substitution would
produce a membership cycle. Thus the root designation and ordinary
entries live in disjoint parts of the separated diagram.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (record diagramTest recordDepth entryDepth orderedDepth numberDepth atomTest)
open HistoryAgreement.Graph (Ground)
open Row.Unary.Lookup (entryI openEntry member)
open Search.Reflection.Operation.Forward.Joint (insertAt)
open private Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D T r i j s t X v w : Fin n} {p : HF.Formula n}
open Row.Rejection.Trail (Fits done)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail.Native (casesAt)

def headerKey (D i s : Fin n) :=
  andF (entry D i s) (.imp (number i) .bot)

theorem headerSize (D i s : Fin n) : depth (headerKey D i s) ≤ 100 := by
  simp only [headerKey,depth_and,entryDepth,depth,numberDepth]
  decide

theorem headerMap (f : Fin n → Fin m) :
    rename f (headerKey D i s) = headerKey (f D) (f i) (f s) := by
  rw [headerKey,Line.rename_and,Order.renameEntry,rename,Line.rename_number]
  rfl

theorem conflict (A : Base Γ) (G : Ground Γ U) (ni : Pf Γ (number i) 0)
    (eq : Pf Γ (.eq i U) 24) : Pf Γ .bot 200 := by
  have h : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]; decide +kernel
  have y := G.closed
  rw [Line.closedF,Line.rename_and,Line.rename_and] at y h
  have t := y.right (fit (by omega))
  rw [depth_and] at h
  have l : Pf Γ (.all (.imp (number 0) (.mem 0 U.succ))) 144 := t.left (fit (by omega))
  have v : Pf Γ ((number i).imp (.mem i U)) 146 :=
    (l.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have b := ap (Order.AtRank.mem (by decide) G.site.eq eq
    (Order.AtRank.refl (by decide) G.site.eq U)) (ap v ni)
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  exact ((((no.allE U).allE U).mp b).mp b).enlarge (of_decide_eq_true rfl) (by decide)

theorem headerComplete (A : Base Γ) (G : Ground Γ U)
    (head : Pf Γ (entry D U r) 237)
    (a : Pf Γ (andF (.eq i U) (.eq s r)) 0) : Pf Γ (headerKey D i s) 2000 := by
  let e := Force.addContext Γ (number U)
  have v := Order.AtRank.refl (k:=K) (by decide) G.site.eq U
  have b := conflict (i:=U) (A.map e) (G.map e) (get List.mem_cons_self)
    (pad (extra _ v) (by decide))
  have c : Pf Γ (headerKey D U r) 261 :=
    ((done head).and (done b).imp) ((headerSize ..).trans (by decide))
  have p : Order.AtRank.Agree K Γ (three D U r) (three D i s) 29 := by
    intro x
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0))) x
    · have t := pad (e:=29) (Order.AtRank.refl (k:=K) (by decide) G.site.eq D) (by decide)
      exact ⟨t,t⟩
    · have t := a.left (of_decide_eq_true rfl)
      exact ⟨Order.AtRank.symm (by decide) G.site.eq t,pad t (by decide)⟩
    · have t := a.right (of_decide_eq_true rfl)
      exact ⟨Order.AtRank.symm (by decide) G.site.eq t,pad t (by decide)⟩
  have d := headerSize (0 : Fin 3) 1 2
  have g := Order.AtRank.congr G.site.eq (headerKey 0 1 2)
    (by unfold K; omega) _ _ p (by decide)
  rw [headerMap,headerMap] at g
  exact pad (ap g c) (by omega)

theorem headerSound
    (a : Pf Γ (record i s U T r) 3148)
    (b : Pf Γ (.imp (number i) .bot) 24) : Pf Γ (andF (.eq i U) (.eq s r)) 4000 := by
  let H := andF (.eq i U) (.eq s r)
  let R := andF (number i) (andF (.mem s U) (rename (three s i T) atomTest))
  let Γ' := record i s U T r :: Γ
  have s1 : depth (orF H R) ≤ 800 := (recordDepth i s U T r).le.trans (by decide)
  have t : Pf (R :: Γ') R 0 := get List.mem_cons_self
  have k := ap (extra R (extra _ b))
    (t.left (fit ((Row.Rejection.Trail.Native.orSize s1).2.trans (by decide))))
  have z : Pf (R :: Γ') H 500 :=
    (extra (H.imp .bot) k).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  have v := casesAt (Q:=H) (P:=H) (R:=R) (get (Γ:=Γ') List.mem_cons_self) s1
    (of_decide_eq_true rfl) (get List.mem_cons_self) z
  exact pad (v.inlineProof a) (by decide)

theorem atomSound (A : Base Γ) (G : Ground Γ U)
    (a : Pf Γ (record i s U T r) 3148)
    (ni : Pf Γ (number i) 0) : Pf Γ (rename (three s i T) atomTest) 4000 := by
  let H := andF (.eq i U) (.eq s r)
  let R := andF (number i) (andF (.mem s U) (rename (three s i T) atomTest))
  let Γ' := record i s U T r :: Γ
  let Q := rename (three s i T) atomTest
  have s1 : depth (orF H R) ≤ 800 := (recordDepth i s U T r).le.trans (by decide)
  have b : Pf (H :: Γ') H 0 := get List.mem_cons_self
  have e := Force.comp (Force.addContext Γ (record i s U T r)) (Force.addContext Γ' H)
  have k := conflict (A.map e) (G.map e) (extra H (extra _ ni))
    (b.left (of_decide_eq_true rfl))
  have u : depth Q ≤ 200 := by unfold Q; rw [depth_rename,DecoderLookup.atomDepth]; decide
  have z : Pf (H :: Γ') Q 500 := by
    apply (extra (Q.imp .bot) k).impI.classical.enlarge _ (by decide)
    simp only [price,depth,K]; omega
  have w : Pf (R :: Γ') R 0 := get List.mem_cons_self
  have hr := (Row.Rejection.Trail.Native.orSize s1).2
  have v := casesAt (Q:=Q) (P:=H) (R:=R) (get (Γ:=Γ') List.mem_cons_self) s1
    (room (u.trans (by decide))) z
    (pad ((w.right (fit (hr.trans (by decide)))).right
      (fit ((Row.Rejection.Trail.Native.andSize hr).2.trans (by decide)))) (by decide))
  exact pad (v.inlineProof a) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
