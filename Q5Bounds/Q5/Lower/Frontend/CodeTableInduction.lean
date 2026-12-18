import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonPacked
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRoom

/-! # A derived rule for internal finite tables

For a predicate P with one address and four environment slots, construct
two numbers M and v. At every i < l, division of v by M(i+1)+1 has zero
remainder exactly when P(i) holds. Both quantification over i and the
existence of the two numbers belong to the object theory. The proof
uses numerical induction on the common multiple and on the product
prefix through the existing finite arithmetic construction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.TableInduction
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open Row.MP.Witness.Reach.Pure (Div Mod divSizeSmall divRename)
open Row.Rejection.Probe.Logic
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get carry fit ap)
open HistoryAgreement.Graph (Ground)
open Prepared.Comparison (Packed withPacked)
open private Line.rename_and Line.rename_ex Line.rename_prod Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {q : HF.Formula n}
    {P : HF.Formula 5} {σ : Fin 4 → Fin n} {U B M l i s u v : Fin n}

def equation (P : HF.Formula 5) (σ : Fin 4 → Fin n) (v i B : Fin n) : HF.Formula n :=
  andF ((Div B v).imp (Strong.test P σ i)) ((Strong.test P σ i).imp (Div B v))

def entry (P : HF.Formula 5) (σ : Fin 4 → Fin n) (M v i s u B : Fin n) :=
  (successor i s).imp ((prodF M s u).imp ((successor u B).imp (equation P σ v i B)))

def rows (P : HF.Formula 5) (σ : Fin 4 → Fin n) (l M v : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.imp (.mem 0 l.succ)
    (.all (.all (.all (entry P (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ σ)
      M.succ.succ.succ.succ v.succ.succ.succ.succ 3 2 1 0))))))

def table (P : HF.Formula 5) (σ : Fin 4 → Fin n) (l : Fin n) : HF.Formula n :=
  ex (ex (andF (number 1) (andF (number 0)
    (rows P (Fin.succ ∘ Fin.succ ∘ σ) l.succ.succ 1 0))))

theorem equationSize (small : depth P ≤ 1000) (v i B : Fin n) :
    depth (equation P σ v i B) ≤ 1010 := by
  have h := divSizeSmall B v
  simp only [equation,depth_and,depth,Strong.test,depth_rename]
  omega

theorem entrySize (small : depth P ≤ 1000) (M v i s u B : Fin n) :
    depth (entry P σ M v i s u B) ≤ 1020 := by
  have h := equationSize (σ:=σ) small v i B
  simp only [entry,depth,AddAdvance.succDepth,Unpair.prodDepth]
  omega

theorem rowsSize (small : depth P ≤ 1000) (l M v : Fin n) :
    depth (rows P σ l M v) ≤ 1040 := by
  have h := entrySize (σ:=Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ σ)
    small M.succ.succ.succ.succ v.succ.succ.succ.succ 3 2 1 0
  simp only [rows,depth,AddAdvance.numDepth]
  omega

theorem tableSize (small : depth P ≤ 1000) (σ : Fin 4 → Fin n) (l : Fin n) :
    depth (table P σ l) ≤ 1070 := by
  have h := rowsSize (σ:=Fin.succ ∘ Fin.succ ∘ σ) small l.succ.succ 1 0
  simp only [table,depth_ex,depth_and,AddAdvance.numDepth]
  omega

theorem renameRows (f : Fin n → Fin m) :
    rename f (rows P σ l M v) = rows P (f ∘ σ) (f l) (f M) (f v) := by
  simp only [rows,entry,equation,rename,Line.rename_and,Line.rename_number,Line.rename_prod,
    divRename,Strong.renameTest]
  rfl

theorem renameTable (f : Fin n → Fin m) :
    rename f (table P σ l) = table P (f ∘ σ) (f l) := by
  rw [table,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and,
    Line.rename_number,renameRows]
  rfl

theorem lookup (p : Packed Γ P σ l M v) (mod : Mod Γ M i s u B)
    (lt : AddSeed.Pf Γ (.mem i l) 0) : Pf Γ (equation P σ v i B) 1200 := by
  let bit := Div B v
  let pred := Strong.test P σ i
  have e := Force.addContext Γ bit
  have j := Force.addContext Γ pred
  have h := divSizeSmall B v
  have t : depth pred ≤ 1000 := by
    unfold pred Strong.test
    rw [depth_rename]
    exact p.small
  have read : Pf Γ (bit.imp pred) 1176 := by
    have y := (p.map e).read (mod.map e) (AddSeed.extra bit lt) (get (d:=0) List.mem_cons_self)
    exact y.impI.enlarge (max_le le_rfl (by
      change price (bit.imp pred) ≤ Strong.K
      rw [price,depth,Strong.K];unfold bit;omega)) (by decide)
  have write : Pf Γ (pred.imp bit) 1176 := by
    have y := (p.map j).write (mod.map j) (AddSeed.extra pred lt) (get (d:=0) List.mem_cons_self)
    exact y.impI.enlarge (max_le le_rfl (by
      change price (pred.imp bit) ≤ Strong.K
      rw [price,depth,Strong.K];unfold bit;omega)) (by decide)
  exact read.andI write (fit ((equationSize (σ:=σ) p.small v i B).trans (by decide)))

private theorem fresh (Γ : List (HF.Formula n)) :
    Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
  fun _ h => List.mem_map_of_mem h

theorem lookupAll (p : Packed Γ P σ l M v) : Pf Γ (rows P σ l M v) 1232 := by
  let N := number (0 : Fin (n+1))
  let L := HF.Formula.mem 0 l.succ
  let Θ := L :: N :: Γ.map (rename Fin.succ)
  let a := Force.comp (Values.bind Γ N) (Force.addContext _ L)
  let j := Force.comp (fresh Θ) (Force.comp (fresh _) (fresh _))
  let S := successor (3 : Fin (n+4)) 2
  let T := prodF M.succ.succ.succ.succ 2 1
  let Z := successor (1 : Fin (n+4)) 0
  let k := Force.comp j (Force.comp (Force.addContext _ S)
    (Force.comp (Force.addContext _ T) (Force.addContext _ Z)))
  have h : AddSeed.Pf Θ N 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have t : AddSeed.Pf Θ L 0 := AddSeed.get List.mem_cons_self
  have b := lookup (i:=3) (s:=2) (u:=1) (B:=0) (p.map (Force.comp a k))
    ⟨AddSeed.pad (Values.num k h) (by decide),AddSeed.get (.tail _ (.tail _ List.mem_cons_self)),
      AddSeed.get (.tail _ List.mem_cons_self),AddSeed.get List.mem_cons_self⟩ (Values.carry k t)
  apply b.impI.impI.impI.allI.allI.allI.impI.impI.allI.enlarge _ (by decide)
  have y := divSizeSmall (0 : Fin (n+4)) v.succ.succ.succ.succ
  have bound := p.small
  simp only [price,depth,S,T,Z,N,L,Unpair.prodDepth,AddAdvance.succDepth,equation,
    depth_and,Strong.test,depth_rename,AddAdvance.numDepth,Strong.K,Function.comp_apply,id_eq]
  omega

theorem introduce (p : Packed Γ P σ l M v)
    (nm : AddSeed.Pf Γ (number M) 0) (nv : AddSeed.Pf Γ (number v) 0) :
    Pf Γ (table P σ l) 1304 := by
  have b : Build Γ (table P σ l) Strong.K 1304 := by
    unfold table
    apply Build.two (d:=1280) M v
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Line.rename_number,renameRows]
    exact Build.and (d:=0) (e:=1256) (done (nm.enlarge (by decide) le_rfl))
      (Build.and (d:=0) (e:=1232) (done (nv.enlarge (by decide) le_rfl)) (done (lookupAll p)))
  exact b (fit ((tableSize p.small σ l).trans (by decide)))

theorem build (A : Base Γ) (G : Ground Γ U)
    (common : Order.closed n (RawSeparate.sepF Finite.multipleTest) ∈ Γ)
    (product : Order.closed n (RawSeparate.sepF Finite.productTest) ∈ Γ)
    (filter : Order.closed n (RawSeparate.sepF P) ∈ Γ)
    (small : depth P ≤ 1000) (nl : AddSeed.Pf Γ (number l) 512)
    (σ : Fin 4 → Fin n) :
    Pf Γ (table P σ l) (2^232+2^230+10100) := by
  refine withPacked (d:=1304) (q:=table P σ l) A G common product filter small nl σ
    ((tableSize small σ l).trans (by decide)) ?_
  intro r Λ g e M v nm nv p
  rw [renameTable]
  exact introduce p nm nv

/-! ## Reading a table supplied by the derived rule

A consumer sees the numerical fields and the universal law in the same
extension. It can choose a particular index later. The equation follows
by ordinary universal elimination and application of the modulus facts.
-/
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem renameEntry (f : Fin n → Fin m) :
    rename f (entry P σ M v i s u B) =
      entry P (f ∘ σ) (f M) (f v) (f i) (f s) (f u) (f B) := by
  simp only [entry,equation,rename,Line.rename_and,Line.rename_prod,divRename,Strong.renameTest]
  rfl

theorem read (small : depth P ≤ 1000) (h : Pf Γ (rows P σ l M v) 0)
    (mod : Mod Γ M i s u B) (lt : AddSeed.Pf Γ (.mem i l) 0) :
    Pf Γ (equation P σ v i B) 523 := by
  have a := (h.allE i).enlarge
    (max_le le_rfl (fit ((rowsSize (σ:=σ) small l M v).trans (by decide)))) le_rfl
  simp only [rename,Line.rename_number,renameEntry] at a
  let I := HF.Formula.all (.all (.all (entry P (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ σ)
    M.succ.succ.succ v.succ.succ.succ i.succ.succ.succ 2 1 0)))
  have b : Pf Γ I 514 := ap (ap a (mod.ni.enlarge (by decide) le_rfl))
    (lt.enlarge (by decide) le_rfl)
  have p : price I ≤ Strong.K := fit (by
    have := entrySize (σ:=Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ σ) small
      M.succ.succ.succ v.succ.succ.succ i.succ.succ.succ 2 1 0
    simp only [I,depth]
    omega)
  have c := (b.allE s).enlarge (max_le le_rfl p) le_rfl
  simp only [rename,renameEntry] at c
  let J := HF.Formula.all (.all (entry P (Fin.succ ∘ Fin.succ ∘ σ)
    M.succ.succ v.succ.succ i.succ.succ s.succ.succ 1 0))
  have p' : price J ≤ Strong.K := fit (by
    have := entrySize (σ:=Fin.succ ∘ Fin.succ ∘ σ) small
      M.succ.succ v.succ.succ i.succ.succ s.succ.succ 1 0
    simp only [J,depth]
    omega)
  have t := ((show Pf Γ J 516 from c).allE u).enlarge (max_le le_rfl p') le_rfl
  simp only [rename,renameEntry] at t
  let K := HF.Formula.all (entry P (Fin.succ ∘ σ)
    M.succ v.succ i.succ s.succ u.succ 0)
  have p'' : price K ≤ Strong.K := fit (by
    have := entrySize (σ:=Fin.succ ∘ σ) small M.succ v.succ i.succ s.succ u.succ 0
    simp only [K,depth]
    omega)
  have z := ((show Pf Γ K 518 from t).allE B).enlarge (max_le le_rfl p'') le_rfl
  rw [renameEntry] at z
  exact ap (ap (ap z (mod.first.enlarge (by decide) le_rfl))
    (mod.product.enlarge (by decide) le_rfl)) (mod.last.enlarge (by decide) le_rfl)

theorem withCode (A : Base Γ) (G : Ground Γ U)
    (common : Order.closed n (RawSeparate.sepF Finite.multipleTest) ∈ Γ)
    (product : Order.closed n (RawSeparate.sepF Finite.productTest) ∈ Γ)
    (filter : Order.closed n (RawSeparate.sepF P) ∈ Γ)
    (small : depth P ≤ 1000) (nl : AddSeed.Pf Γ (number l) 512)
    (σ : Fin 4 → Fin n) (sq : depth q ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ M v c, AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
        AddSeed.Pf Δ (number c) 0 → AddSeed.Pf Δ (successor v c) 0 →
        Pf Δ (rows P (g ∘ σ) (g l) M v) 0 → Pf Δ (rename g q) d) :
    Pf Γ q (max (d+2232) (2^232+2^230)+10100) := by
  refine withPacked (d:=d+2232) A G common product filter small nl σ sq ?_
  intro m Δ f e M v nm nv p
  refine Row.Rejection.Trail.nextNumber (d:=d+1232) (A.map e) nv
    (by rw [depth_rename]; exact sq) ?_
  intro m' Θ g j c nc next
  let R := rows P ((g ∘ f) ∘ σ) (g (f l)) (g M) (g v)
  have h := Force.addContext Θ R
  have closed := body (Force.comp (Force.comp e j) h) (g M) (g v) c
    (AddSeed.extra R (Values.num j nm)) (AddSeed.extra R (Values.num j nv))
    (AddSeed.extra R nc) (AddSeed.extra R next) (get List.mem_cons_self)
  rw [Line.rename_comp]
  exact pad (closed.inlineProof (lookupAll (p.map j))) (by omega)

end Q5Bounds.Frontend.SetProof.TableInduction
end
