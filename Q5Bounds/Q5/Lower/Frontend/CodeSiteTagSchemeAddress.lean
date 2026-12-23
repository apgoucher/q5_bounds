import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagScheme
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonPacked

/-! # Stability and physical addressing of the schema table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

theorem shiftMap (f : Fin n → Fin m) :
    rename f (shift k i j) = shift k (f i) (f j) := by
  cases k <;> rfl

theorem pairOfMap (f : Fin n → Fin m) :
    rename f (pairOf T s t i j) = pairOf (f T) (f s) (f t) (f i) (f j) := by
  simp only [pairOf,rename,Line.rename_number,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair,sameMap]
  rfl

theorem farMap (f : Fin n → Fin m) :
    rename f (far k T s t z) = far k (f T) (f s) (f t) (f z) := by
  simp only [far,rename,Line.rename_number,shiftMap,pairOfMap]
  rfl

theorem halvesMap (f : Fin n → Fin m) :
    rename f (halves k T s t i j h) = halves k (f T) (f s) (f t) (f i) (f j) (f h) := by
  cases k <;> simp only [halves,Line.rename_and,boundMap,farMap,↓reduceIte,Bool.false_eq_true]

theorem windowMap (f : Fin n → Fin m) :
    rename f (window k T s t z) = window k (f T) (f s) (f t) (f z) := by
  simp only [window,rename,halvesMap]
  rfl

theorem agreesMap (f : Fin n → Fin m) :
    rename f (agrees k U T s t z) = agrees k (f U) (f T) (f s) (f t) (f z) := by
  simp only [agrees,Line.rename_and,rename,windowMap]

theorem bodyMap (f : Fin n → Fin m) :
    rename f (body k U T D z a b) = body k (f U) (f T) (f D) (f z) (f a) (f b) := by
  simp only [body,rename,agreesMap,payloadMap]
  rfl

theorem binaryMap (f : Fin n → Fin m) (j : Nat) :
    rename f (MP.Tag.binary j z a b) = MP.Tag.binary j (f z) (f a) (f b) := by
  simp only [MP.Tag.binary,tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

theorem branchMap (f : Fin n → Fin m) :
    rename f (branch k U T D z a b) = branch k (f U) (f T) (f D) (f z) (f a) (f b) := by
  simp only [branch,rename,binaryMap,bodyMap]
  rfl

theorem validMap (f : Fin n → Fin m) :
    rename f (valid U D a) = valid (f U) (f D) (f a) := by
  simp only [valid,rename,satMap]
  rfl

theorem rowMap (f : Fin n → Fin m) :
    rename f (row form U T D z a b) = row form (f U) (f T) (f D) (f z) (f a) (f b) := by
  cases form <;> simp only [row,↓reduceIte,Bool.false_eq_true,validMap,Line.rename_and,branchMap]

theorem onIndexMap (f : Fin n → Fin m) :
    rename f (onIndex form i U T D) = onIndex form (f i) (f U) (f T) (f D) := by
  simp only [onIndex,rename,indexMap,rowMap]
  rfl

theorem memberMap (f : Fin n → Fin m) :
    rename f (member i U T D) = member (f i) (f U) (f T) (f D) := by
  simp only [member,Line.rename_and,onIndexMap]

theorem testCode (i U T D : Fin n) :
    Strong.test code (four U T D U) i = member i U T D := by
  rw [Strong.test,code,memberMap]
  rfl

open Probe.Logic.Special.Alignment (withAddress)
open MP.Tag (mapPair mapLit cancel)
variable {z' a' b' : Fin n}

theorem readAt (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (src : Pf Γ (member i U T D) d) :
    Pf Γ (row form U T D z a b) (d+200) := by
  have v : Pf Γ (onIndex form i U T D) (d+24) := by
    have s := fit ((memberSize i U T D).trans (by decide))
    cases form
    · exact src.left s
    · exact src.right s
  have sz := onIndexSize form i U T D
  have u := (v.allE z).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  simp only [onIndex,depth] at sz
  have v' := (u.allE a).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename] at v'
  have e := (v'.allE b).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename,indexMap,rowMap] at e
  exact pad (ap e (q.read (by split <;> decide))) (by omega)

private def six (U T D z a b : Fin n) : Fin 6 → Fin n :=
  Fin.cases U (Fin.cases T (Fin.cases D (SetArithmetic.three z a b)))

theorem changeRow (C : MP.Context Γ U) (p : Pf Γ (row form U T D z a b) d)
    (ez : Pf Γ (.eq z z') (2^225)) (ea : Pf Γ (.eq a a') (2^225))
    (eb : Pf Γ (.eq b b') (2^225)) :
    Pf Γ (row form U T D z' a' b') (max d (2^225)+3000) := by
  have e (z : Fin n) : Pf Γ (.eq z z) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) C.env z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (six U T D z a b) (six U T D z' a' b') (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))))
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) C.env ez⟩
    · exact ⟨pad ea (by decide),Order.AtRank.symm (by decide) C.env ea⟩
    · exact ⟨pad eb (by decide),Order.AtRank.symm (by decide) C.env eb⟩
  have sz := rowSize form (0 : Fin 6) 1 2 3 4 5
  have l := Order.AtRank.congr C.env (row form 0 1 2 3 4 5)
    (by unfold Strong.K;omega) _ _ w (by decide)
  rw [rowMap,rowMap] at l
  exact pad (ap l p) (by omega)

private theorem atIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z a b, Pf Δ (Probe.Logic.Special.Alignment.index (if form then 1 else 0) (g i) z a b) 0 →
    Pf Δ (row form (g U) (g T) (g D) z a b) d) :
    Pf Γ (onIndex form i U T D) (d+14) := by
  let P := Probe.Logic.Special.Alignment.index (if form then 1 else 0) i.succ.succ.succ 2 1 0
  let H := Γ.map (rename Fin.succ)
  let Θ := H.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ H Θ := fun _ h => List.mem_map_of_mem h
  have e := Force.comp j (Force.comp k (Strong.bind Θ P))
  have u := body e 2 1 0 (get List.mem_cons_self)
  have sz := onIndexSize form i U T D
  apply u.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [onIndex,depth] at sz
  simp only [depth,P,Function.comp_apply] at sz ⊢
  unfold Strong.K
  omega

private theorem atCase (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (src : Pf Γ (row form U T D z a b) d) (k : Bool) :
    Pf Γ (onIndex k i U T D) (max d (2^225)+3214) := by
  refine atIntro (d:=max d (2^225)+3200) ?_
  intro m Δ g e z' a' b' t
  apply withAddress t (by split <;> decide) ((rowSize ..).trans (by decide))
  intro l Θ f j' h' r' w' t'
  rw [rowMap]
  have E := Force.comp e j'
  have Q := q.map E
  have C' := C.map E
  by_cases same : k = form
  · subst k
    have w := carry E src
    rw [rowMap] at w
    obtain ⟨ez,ea,eb⟩ := Q.equal t' C'
    exact changeRow C' w ez ea eb
  · have ne : (if k then 1 else 0) ≠ (if form then 1 else 0 : Nat) := by
      cases k <;> cases form <;> first | exact (same rfl).elim | decide
    have L := Gate.Label.ofPair C' (pad Q.label (by decide)) (pad Q.outer (by decide))
      (by split <;> decide)
    have o := L.deny (Force.sameContext Θ) ne (by split <;> decide) t'.label t'.outer
    let R := row k (f (g U)) (f (g T)) (f (g D)) (f z') (f a') (f b')
    have sz : depth R ≤ 203 := rowSize ..
    apply (extra (R.imp .bot) o).impI.classical.enlarge _ (by omega)
    simp only [Strong.K,price,depth]
    omega

theorem writeAt (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (src : Pf Γ (row form U T D z a b) d) :
    Pf Γ (member i U T D) (max d (2^225)+3300) := by
  have sm := fit ((memberSize i U T D).trans (by decide))
  exact pad ((atCase q C src false).andI (atCase q C src true) sm) (by omega)

open MP.Witness.Reach.Pure (Mod Div)
variable {B : Fin n}

def Table (Γ : List (HF.Formula n)) (U T D l M v : Fin n) :=
  Comparison.Packed Γ code (four U T D U) l M v

theorem Table.map (src : Table Γ U T D l M v) (e : Force.extend f Γ Δ) :
    Table Δ (f U) (f T) (f D) (f l) (f M) (f v) := by
  have p := Comparison.Packed.map src e
  rw [four_map] at p
  exact p

theorem Table.read (c : Table Γ U T D l M v)
    (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) : Pf Γ (row form U T D z a b) (max d 1024+300) := by
  have t := Comparison.Packed.read c m il src
  rw [testCode] at t
  exact readAt q t

theorem Table.write (c : Table Γ U T D l M v)
    (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (row form U T D z a b) d) :
    Pf Γ (Div B v) (max d (2^225)+3500) := by
  have j := writeAt q C src
  rw [← testCode] at j
  exact pad (Comparison.Packed.write c m il j) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
