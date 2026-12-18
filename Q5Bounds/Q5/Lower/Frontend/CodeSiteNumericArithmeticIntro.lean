import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateFunctional
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagCode
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericNatural

/-! # Restricting finite arithmetic iteration to a live rank

Register the graph of each numerical operation at its fixed left
operand. Only the elementary equations at zero and successor are
required to verify this graph as a witness. -/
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

open Row.MP.Witness.Reach (Base)
open DecoderArithmetic.Unpair.LeftProof (sameAdd sameMul)
variable {mul : Bool}

variable {v r t q u : Fin n} {P Q : HF.Formula n}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_number Line.rename_and Line.rename_comp
  Line.rename_plus Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem relPre (g : Fin n → Fin m) {o : Nat} (u : Fin o) (η : Fin m → Fin o)
    (p : HF.Formula n) : rel (rename g p) u η = rel p u (η ∘ g) := by
  induction p generalizing m o with
  | bot | eq | mem => rfl
  | imp p q i j => rw [rename,rel,rel,i,j]
  | all p i =>
    rw [rename,rel,rel,i]
    refine congrArg HF.Formula.all (congrArg (HF.Formula.imp _) (congrArg (rel p u.succ) ?_))
    funext a
    exact Fin.cases rfl (fun _ => rfl) a

theorem relMap (g : Fin n → Fin m) (x : Fin n) (p : HF.Formula n) :
    rename g (rel p x id) = rel (rename g p) (g x) id := by
  rw [Tag.renameRel,relPre]
  rfl

theorem relIntro (sp : depth A ≤ 500) (l : Pf Γ (.mem a U) e)
    (h : Pf Γ (rel (rename (atSlot a) A) U id) d) :
    Pf Γ (rel (ex A) U id) (max d e+8) := by
  rw [relExists]
  let Z := rel A U.succ id
  let L := HF.Formula.mem 0 U.succ
  let R := HF.Formula.all (L.imp (Z.imp .bot))
  have z : depth Z ≤ 1000 := (relSize A U.succ).trans (by omega)
  have t := ((get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self).allE a).enlarge
    (max_le le_rfl (fit (by simp only [L,depth];omega))) le_rfl
  have h' : Pf Γ (rename (atSlot a) Z) d := by rw [show Z = rel A U.succ id from rfl,relMap];exact h
  exact (ap (ap t (extra R l)) (extra R h')).impI.enlarge
    (by simp only [price,R,L,depth,depth_rename];unfold K;omega) (by omega)

theorem relAnd (sp : depth P ≤ 500) (sq : depth Q ≤ 500)
    (a : Pf Γ (rel P U id) d) (b : Pf Γ (rel Q U id) e) :
    Pf Γ (rel (andF P Q) U id) (max d e+24) := by
  have s := relSize P U
  have t := relSize Q U
  exact a.andI b (fit (by rw [depth_and];omega))

theorem entryWrite (h : Ground Γ U) (r : Table Γ mul x U R)
    (ny : Pf Γ (number y) 0) (nz : Pf Γ (number z) 0)
    (p : Pf Γ (op mul x y z) d) : Pf Γ (rel (entry R y z) U id) (d+13000) := by
  have q := opSmall mul x y z
  have v := (applies r y z).symm.use p
    (by rw [price,depth,AddSeed.entryDepth];unfold K;omega)
  let Y := HF.Formula.mem y U
  let Z := HF.Formula.mem z U
  let i := Force.comp (Force.addContext Γ Y) (Force.addContext _ Z)
  have b := entryRead (U:=U) (x:=y) (y:=z) (h.map i) (extra _ (extra _ r.live))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have a := relSize (entry R y z) U
  rw [AddSeed.entryDepth] at a
  have u := b.use (extra Z (extra Y v))
    (by rw [price,depth,AddSeed.entryDepth];unfold K;omega)
  have l := Row.Rejection.Term.inRegion h (pad ny (by decide))
  have k := Row.Rejection.Term.inRegion h (pad nz (by decide))
  exact pad ((u.inlineProof (extra Y k)).inlineProof l) (by omega)

def init (mul : Bool) (x v : Fin n) : HF.Formula n := if mul then empty v else .eq x v

def advance (mul : Bool) (x v w : Fin n) :=
  if mul then plus v x w else successor v w

def action (mul : Bool) (R x i v j w : Fin n) :=
  andF (entry R i v) (andF (successor i j)
    (andF (advance mul x v w) (entry R j w)))

def atIndex (mul : Bool) (R x i : Fin n) :=
  ex (ex (ex (action mul R.succ.succ.succ x.succ.succ.succ i.succ.succ.succ 2 1 0)))

def closes (mul : Bool) (R x y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 y.succ) (atIndex mul R.succ x.succ 0))

def sequence (mul : Bool) (R x y z u v : Fin n) :=
  andF (empty u) (andF (init mul x v) (andF (entry R u v)
    (andF (entry R y z) (andF (functional R) (closes mul R x y)))))

def iter (mul : Bool) (x y z : Fin n) :=
  ex (ex (ex (sequence mul 2 x.succ.succ.succ y.succ.succ.succ z.succ.succ.succ 1 0)))

theorem opShape (mul : Bool) (x y z : Fin n) :
    op mul x y z =
      andF (number x) (andF (number y) (andF (number z) (iter mul x y z))) := by
  cases mul <;> rfl

theorem initMap (mul : Bool) (g : Fin n → Fin m) (x v : Fin n) :
    rename g (init mul x v) = init mul (g x) (g v) := by
  cases mul <;> rfl

theorem advanceMap (mul : Bool) (g : Fin n → Fin m) (x v w : Fin n) :
    rename g (advance mul x v w) = advance mul (g x) (g v) (g w) := by
  cases mul
  · rfl
  · exact Line.rename_plus ..

theorem succMap (g : Fin n → Fin m) (i j : Fin n) :
    rename g (successor i j) = successor (g i) (g j) := rfl

theorem emptyMap (g : Fin n → Fin m) (i : Fin n) :
    rename g (empty i) = empty (g i) := rfl

theorem actionMap (mul : Bool) (g : Fin n → Fin m) (R x i v j w : Fin n) :
    rename g (action mul R x i v j w) =
      action mul (g R) (g x) (g i) (g v) (g j) (g w) := by
  simp only [action,Line.rename_and,Order.renameEntry,succMap,advanceMap]

theorem indexMap (mul : Bool) (g : Fin n → Fin m) (R x i : Fin n) :
    rename g (atIndex mul R x i) = atIndex mul (g R) (g x) (g i) := by
  simp only [atIndex,Line.rename_ex,actionMap]
  rfl

theorem closesMap (mul : Bool) (g : Fin n → Fin m) (R x y : Fin n) :
    rename g (closes mul R x y) = closes mul (g R) (g x) (g y) := by
  simp only [closes,rename,indexMap]
  rfl

theorem functionMap (g : Fin n → Fin m) (R : Fin n) :
    rename g (functional R) = functional (g R) := by
  simp only [functional,rename,Order.renameEntry]
  rfl

theorem sequenceMap (mul : Bool) (g : Fin n → Fin m) (R x y z u v : Fin n) :
    rename g (sequence mul R x y z u v) =
      sequence mul (g R) (g x) (g y) (g z) (g u) (g v) := by
  simp only [sequence,Line.rename_and,emptyMap,initMap,Order.renameEntry,functionMap,closesMap]

theorem iterMap (mul : Bool) (g : Fin n → Fin m) (x y z : Fin n) :
    rename g (iter mul x y z) = iter mul (g x) (g y) (g z) := by
  simp only [iter,Line.rename_ex,sequenceMap]
  rfl

theorem initSmall (mul : Bool) (x v : Fin n) : depth (init mul x v) ≤ 3 := by
  cases mul <;> exact of_decide_eq_true rfl
theorem advanceSmall (mul : Bool) (x v w : Fin n) : depth (advance mul x v w) ≤ 80 := by
  cases mul
  · rw [show advance false x v w = successor v w from rfl,AddAdvance.succDepth];decide
  · exact (AddAdvance.graphDepth v x w).le.trans (by decide)
theorem actionSmall (mul : Bool) (R x i v j w : Fin n) :
    depth (action mul R x i v j w) ≤ 96 := by
  have h := advanceSmall mul x v w
  simp only [action,depth_and,AddAdvance.succDepth,AddSeed.entryDepth]
  omega

theorem indexSmall (mul : Bool) (R x i : Fin n) : depth (atIndex mul R x i) ≤ 110 := by
  have h := actionSmall mul R.succ.succ.succ x.succ.succ.succ i.succ.succ.succ 2 1 0
  simp only [atIndex,depth_ex]
  omega

theorem closesSmall (mul : Bool) (R x y : Fin n) : depth (closes mul R x y) ≤ 112 := by
  have h := indexSmall mul R.succ x.succ 0
  simp only [closes,depth];omega

theorem functionalSmall (R : Fin n) : depth (functional R) ≤ 32 := by
  simp only [functional,depth,AddSeed.entryDepth];decide

theorem emptySmall (u : Fin n) : depth (empty u) ≤ 3 := of_decide_eq_true rfl

theorem sequenceSmall (mul : Bool) (R x y z u v : Fin n) :
    depth (sequence mul R x y z u v) ≤ 134 := by
  have b := initSmall mul x v
  have c := closesSmall mul R x y
  have h := functionalSmall R
  have e := emptySmall u
  simp only [sequence,depth_and,AddSeed.entryDepth]
  omega

theorem iterSmall (mul : Bool) (x y z : Fin n) : depth (iter mul x y z) ≤ 150 := by
  have h := sequenceSmall mul 2 x.succ.succ.succ y.succ.succ.succ z.succ.succ.succ 1 0
  simp only [iter,depth_ex];omega

open private guarded from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveDomain
open private DecoderArithmetic.Values.stepMul DecoderArithmetic.Values.stepAdd
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitTotal

theorem writeSuccessor (U : Fin n) (h : Pf Γ (successor i j) 0) :
    Pf Γ (rel (successor i j) U id) 40 :=
  guarded (p:=Superhuge.both (.mem 0 j.succ) (orF (.mem 0 i.succ) (.eq 0 i.succ)))
    U (of_decide_eq_true rfl) (pad h (by decide))

theorem writeEmpty (U : Fin n) (h : Pf Γ (empty i) 0) :
    Pf Γ (rel (empty i) U id) 40 :=
  guarded (p:=(HF.Formula.mem 0 i.succ).imp .bot) U (of_decide_eq_true rfl) (pad h (by decide))

theorem pushOp (A : Base Γ) (p : Pf Γ (op mul x i v) 0) (s : Pf Γ (successor i j) 0)
    (a : Pf Γ (advance mul x v w) 0) : Pf Γ (op mul x j w) 2000 := by
  cases mul
  · exact (DecoderArithmetic.Values.stepAdd (x:=x) (i:=i) (z:=v) (j:=j) (v:=w)
      A.facts.data p.arithmetic s.arithmetic a.arithmetic).enlarge (by decide) (by decide)
  · exact (DecoderArithmetic.Values.stepMul (x:=x) (i:=i) (z:=v) (j:=j) (v:=w)
      A.facts.data p.arithmetic s.arithmetic a.arithmetic).enlarge (by decide) (by decide)

def Converts (Γ : List (HF.Formula n)) (U : Fin n) (mul : Bool) (d : Nat) :=
  ∀ {o : Nat} {Θ : List (HF.Formula o)} {f : Fin n → Fin o}, Force.extend f Γ Θ →
  ∀ {x v w}, Pf Θ (advance mul x v w) 0 → Pf Θ (rel (advance mul x v w) (f U) id) d

theorem Converts.map (h : Converts Γ U mul d) (i : Force.extend g Γ Δ) :
    Converts Δ (g U) mul d := fun j => h (Force.comp i j)

private theorem install (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (convert : Converts Γ (s 2) mul d)
    (ni : Pf Γ (number i) 0) (nv : Pf Γ (number v) 0)
    (nj : Pf Γ (number j) 0) (nw : Pf Γ (number w) 0)
    (p : Pf Γ (op mul x i v) 0) (sc : Pf Γ (successor i j) 0)
    (a : Pf Γ (advance mul x v w) 0) :
    Pf Γ (rel (action mul R x i v j w) (s 2) id) (d+16000) := by
  have l := entryWrite B.ground r ni nv p
  have k := writeSuccessor (s 2) sc
  have m := convert (Force.sameContext Γ) (x:=x) (v:=v) (w:=w) a
  have t := entryWrite B.ground r nj nw (pushOp B.basis p sc a)
  have u := advanceSmall mul x v w
  exact pad (relAnd (by rw [AddSeed.entryDepth];decide)
    (by simp only [depth_and,AddAdvance.succDepth,AddSeed.entryDepth];omega) l
    (relAnd (by rw [AddAdvance.succDepth];decide)
      (by rw [depth_and,AddSeed.entryDepth];omega) k
        (relAnd (u.trans (by decide)) (by rw [AddSeed.entryDepth];decide) m t))) (by omega)

private theorem issue (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (convert : Converts Γ (s 2) mul d)
    (ni : Pf Γ (number i) 0) (nv : Pf Γ (number v) 0)
    (nj : Pf Γ (number j) 0) (nw : Pf Γ (number w) 0)
    (p : Pf Γ (op mul x i v) 0) (sc : Pf Γ (successor i j) 0)
    (a : Pf Γ (advance mul x v w) 0) :
    Pf Γ (rel (atIndex mul R x i) (s 2) id) (d+16100) := by
  have h := install B r convert ni nv nj nw p sc a
  have l := Row.Rejection.Term.inRegion B.ground (pad nv (by decide))
  have k := Row.Rejection.Term.inRegion B.ground (pad nj (by decide))
  have t := Row.Rejection.Term.inRegion B.ground (pad nw (by decide))
  have size := indexSmall mul R x i
  unfold atIndex at size ⊢
  simp only [depth_ex] at size
  refine pad (relIntro (d:=d+16030) (by simp only [depth_ex];omega) l ?_) (by omega)
  rw [Line.rename_ex,Line.rename_ex,actionMap]
  change Pf Γ (rel (ex (ex (action mul R.succ.succ x.succ.succ i.succ.succ v.succ.succ 1 0))) _ _) _

  have r₁ := actionSmall mul R.succ.succ x.succ.succ i.succ.succ v.succ.succ 1 0
  refine pad (relIntro (d:=d+16015) (by rw [depth_ex];omega) k ?_) (by omega)
  rw [Line.rename_ex,actionMap]
  change Pf Γ (rel (ex (action mul R.succ x.succ i.succ v.succ j.succ 0)) _ _) _
  refine pad (relIntro (d:=d+16000) ((actionSmall ..).trans (by decide)) t ?_) (by omega)
  rw [actionMap]
  exact h

theorem produce (A : Base Γ) (mul : Bool)
    (nx : Pf Γ (number x) 0) (ni : Pf Γ (number i) 0) (sm : depth Q ≤ 1000)
    (next : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ (op mul x.succ i.succ 0) 0 → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+3100) := by
  have p : Pf Γ (ex (andF (number 0) (op mul x.succ i.succ 0))) 2868 := by
    cases mul
    · exact (A.facts.data.sum (x:=x) (y:=i) nx.arithmetic ni.arithmetic).enlarge (by decide) (by decide)
    · exact (A.facts.data.mulAt (x:=x) (y:=i) nx.arithmetic ni.arithmetic).enlarge (by decide) le_rfl
  have size := opSmall mul x.succ i.succ 0
  exact pad (Row.Unary.Alignment.takeBoth p
    (by rw [depth_ex,depth_and,AddAdvance.numDepth];omega) (sm.trans (by decide)) next) (by omega)

private theorem nextValue (A : Base Γ)
    (nx : Pf Γ (number x) 0) (nv : Pf Γ (number v) 0) (sm : depth Q ≤ 1000)
    (next : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ (advance mul x.succ v.succ 0) 0 → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+3100) := by
  cases mul
  · exact pad (withSuccAt A nv (sm.trans (by decide)) next) (by omega)
  · exact produce A false nv nx sm next

private theorem nextRow (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (c : Converts Γ (s 2) mul d) (nx : Pf Γ (number x) 0) (ni : Pf Γ (number i) 0) :
    Pf Γ (rel (atIndex mul R x i) (s 2) id) (d+24000) := by
  have sm {m} (R x i U : Fin m) : depth (rel (atIndex mul R x i) U id) ≤ 1000 :=
    (relSize _ _).trans (by have a := indexSmall mul R x i;omega)
  refine pad (produce (d:=d+20500) B.basis mul nx ni (sm ..) ?_) (by omega)
  intro Δ e nv p
  rw [relMap,indexMap]
  refine pad (withSuccAt (d:=d+19500) (B.map e).basis (Row.MP.numMap e ni)
    ((sm ..).trans (by decide)) ?_) (by omega)
  intro Θ j nj step
  rw [relMap,indexMap]
  let f := Force.comp e j

  refine pad (nextValue (mul:=mul) (d:=d+16100) (B.map f).basis
    (Row.MP.numMap f nx) (Row.MP.numMap j nv) (sm ..) ?_) (by omega)
  intro Ω k nw a
  rw [relMap,indexMap]
  let l := Force.comp f k
  have g := carry (Force.comp j k) p
  rw [opMap] at g
  have n₁ := Row.MP.numMap l ni
  have n₂ := Row.MP.numMap (Force.comp j k) nv
  have s₁ : Pf Ω (successor i.succ.succ.succ (Fin.succ 0)) 0 := carry k step
  exact issue (B.map l) (r.map l) (c.map l) n₁ n₂ (Row.MP.numMap k nj) nw g s₁ a

theorem writeRows (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (c : Converts Γ (s 2) mul d) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) :
    Pf Γ (rel (closes mul R x y) (s 2) id) (d+35000) := by
  let L := HF.Formula.mem 0 (s 2).succ
  let Y := HF.Formula.mem 0 y.succ
  let T := L :: Γ.map (rename Fin.succ)
  let i := Force.comp (Strong.bind Γ L) (Force.addContext T Y)
  have q := (B.map i).ground.belowNumber (pad (Row.MP.numMap i ny) (by decide))
  have h : Pf (Y::T) (Y.imp (number 0)) 10002 :=
    (q.allE 0).enlarge (of_decide_eq_true rfl) le_rfl

  have ni := ap h (get (d:=0) List.mem_cons_self)
  let j := Force.comp i (Force.addContext _ (number 0))
  have t := nextRow (i:=0) (B.map j) (r.map j) (c.map j)
    (Row.MP.numMap j nx) (get List.mem_cons_self)
  have z : Pf (Y::T) (rel (atIndex mul R.succ x.succ 0) (s 2).succ id) (d+34100) :=
    pad (t.inlineProof ni) (by omega)
  have a := relSize (atIndex mul R.succ x.succ 0) (s 2).succ
  have b := indexSmall mul R.succ x.succ 0
  rw [closes,relBinder,rel]
  exact z.impI.impI.allI.enlarge (by simp only [K,price,Y,L,depth];omega) (by omega)

def start (mul : Bool) (x q : Fin n) := if mul then q else x

private theorem initialData (B : Tag.Supplied Γ G s Λ)
    (nx : Pf Γ (number x) 0) (nq : Pf Γ (number q) 0) (e : Pf Γ (empty q) 0)
    (mul : Bool) :
    Pf Γ (number (start mul x q)) 0 ∧
      Pf Γ (rel (init mul x (start mul x q)) (s 2) id) 40 ∧
      Pf Γ (op mul x q (start mul x q)) 4100 := by
  cases mul
  · exact ⟨nx,pad (Order.AtRank.refl (k:=K) (by decide) B.basis.eq x) (by decide),
      (DecoderArithmetic.Unpair.sumZero (x:=x) (i:=q) B.ground.env
        nx.arithmetic e.arithmetic).enlarge (by decide) (by decide)⟩
  · exact ⟨nq,writeEmpty (s 2) e,
      (DecoderArithmetic.Commutative.productSeed (x:=x) (i:=q) B.ground.env
        nx.arithmetic e.arithmetic).enlarge (by decide) (by decide)⟩

private theorem whole (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (c : Converts Γ (s 2) mul d)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (nz : Pf Γ (number z) 0)
    (p : Pf Γ (op mul x y z) 0)
    (nq : Pf Γ (number q) 0) (e : Pf Γ (empty q) 0) :
    Pf Γ (rel (sequence mul R x y z q (start mul x q)) (s 2) id) (d+66000) := by
  obtain ⟨nd,h,l⟩ := initialData B nx nq e mul
  have a := entryWrite B.ground r nq nd l
  have t := entryWrite B.ground r ny nz p
  have u := relativeFunctional B.basis B.ground r
  have w := writeRows B r c nx ny
  have sz := closesSmall mul R x y
  have sf := functionalSmall R
  have s₀ := initSmall mul x (start mul x q)
  have b := relAnd (sf.trans (by decide)) (sz.trans (by decide)) u w
  have b₁ := relAnd (by rw [AddSeed.entryDepth];decide) (by rw [depth_and];omega) t b
  have b₂ := relAnd (by rw [AddSeed.entryDepth];decide)
    (by simp only [depth_and,AddSeed.entryDepth];omega) a b₁
  have b₃ := relAnd (s₀.trans (by decide))
    (by simp only [depth_and,AddSeed.entryDepth];omega) h b₂
  exact pad (relAnd ((emptySmall _).trans (by decide))
    (by simp only [depth_and,AddSeed.entryDepth];omega) (writeEmpty (s 2) e) b₃) (by omega)

private theorem installGraph (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (c : Converts Γ (s 2) mul d)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (nz : Pf Γ (number z) 0)
    (p : Pf Γ (op mul x y z) 0)
    (nq : Pf Γ (number q) 0) (e : Pf Γ (empty q) 0) :
    Pf Γ (rel (iter mul x y z) (s 2) id) (d+66100) := by
  have h := whole B r c nx ny nz p nq e
  have l := Row.Rejection.Term.inRegion B.ground (pad nq (by decide))
  have t := Row.Rejection.Term.inRegion B.ground
    (pad (initialData B nx nq e mul).1 (by decide))
  have size := iterSmall mul x y z
  unfold iter at size ⊢
  simp only [depth_ex] at size
  refine pad (relIntro (d:=d+66030) (by simp only [depth_ex];omega) r.live ?_) (by omega)
  rw [Line.rename_ex,Line.rename_ex,sequenceMap]
  change Pf Γ (rel (ex (ex (sequence mul R.succ.succ x.succ.succ y.succ.succ z.succ.succ 1 0))) _ _) _
  have r₁ := sequenceSmall mul R.succ.succ x.succ.succ y.succ.succ z.succ.succ 1 0
  refine pad (relIntro (d:=d+66015) (by rw [depth_ex];omega) l ?_) (by omega)
  rw [Line.rename_ex,sequenceMap]
  change Pf Γ (rel (ex (sequence mul R.succ x.succ y.succ z.succ q.succ 0)) _ _) _
  refine pad (relIntro (d:=d+66000) ((sequenceSmall ..).trans (by decide)) t ?_) (by omega)
  rw [sequenceMap]
  exact h

private theorem iteration (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (c : Converts Γ (s 2) mul d)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (nz : Pf Γ (number z) 0)
    (p : Pf Γ (op mul x y z) 0) :
    Pf Γ (rel (iter mul x y z) (s 2) id) (d+67000) := by
  have a := DecoderArithmetic.Values.zero B.basis.facts.data
  have sz := relSize (iter mul x y z) (s 2)
  have t := iterSmall mul x y z
  refine pad (Row.Unary.Alignment.takeBoth (d:=d+66100)
    (a.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    (of_decide_eq_true rfl) (by omega) ?_) (by omega)
  intro Δ e nq zero
  rw [relMap,iterMap]
  have h := carry e p
  rw [opMap] at h
  exact installGraph (B.map e) (r.map e) (c.map e) (Row.MP.numMap e nx)
    (Row.MP.numMap e ny) (Row.MP.numMap e nz) h nq zero

private theorem guards (p : Pf Γ (op mul x y z) 0) :
    Pf Γ (number x) 24 ∧ Pf Γ (number y) 48 ∧ Pf Γ (number z) 72 := by
  have t := opGuards p
  have u := opSmall mul x y z
  rw [opShape] at p u
  exact ⟨p.left (fit (u.trans (by decide))),t⟩

private theorem supplied (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (c : Converts Γ (s 2) mul d)
    (p : Pf Γ (op mul x y z) 0) :
    Pf Γ (rel (op mul x y z) (s 2) id) (d+68000) := by
  obtain ⟨a,b,c'⟩ := guards p
  let T := number z :: number y :: number x :: Γ
  let e := Force.comp (Force.addContext Γ (number x))
    (Force.comp (Force.addContext _ (number y)) (Force.addContext _ (number z)))
  have nx : Pf T (number x) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have ny : Pf T (number y) 0 := get (.tail _ List.mem_cons_self)
  have nz : Pf T (number z) 0 := get List.mem_cons_self
  have t : Pf T (rel (iter mul x y z) (s 2) id) (d+67000) :=
    iteration (B.map e) (r.map e) (c.map e) nx ny nz (extra _ (extra _ (extra _ p)))
  have g : Ground T (s 2) := B.ground.map e
  have sm := iterSmall mul x y z
  have tx := numberIn g nx
  have ty := numberIn g ny
  have tz := numberIn g nz
  have l := relAnd (by rw [AddAdvance.numDepth]; decide) (sm.trans (by decide)) tz t
  have l' := relAnd (by rw [AddAdvance.numDepth]; decide)
    (by simp only [depth_and,AddAdvance.numDepth]; omega) ty l

  have l'' := relAnd (by rw [AddAdvance.numDepth]; decide)
    (by simp only [depth_and,AddAdvance.numDepth]; omega) tx l'
  rw [opShape]
  exact pad (((l''.inlineProof (extra _ (extra _ c'))).inlineProof (extra _ b)).inlineProof a)
    (by omega)

theorem write (B : Tag.Supplied Γ G s Λ) (fee : RawSeparate.sepF (clause mul) ∈ Λ)
    (c : Converts Γ (s 2) mul d) (p : Pf Γ (op mul x y z) 0) :
    Pf Γ (rel (op mul x y z) (s 2) id) (d+69000) := by
  have t := relSize (op mul x y z) (s 2)
  have h := opSmall mul x y z
  refine pad (withTable (d:=d+68000) B mul fee x (by omega) ?_) (by omega)
  intro m Δ g e R q
  rw [relMap,opMap]
  have v := carry e p
  rw [opMap] at v
  exact supplied (B.map e) q (c.map e) v

theorem writeOp (B : Tag.Supplied Γ G s Λ)
    (fees : ∀ m, RawSeparate.sepF (clause m) ∈ Λ) (mul : Bool)
    (v : Pf Γ (op mul x y z) 0) : Pf Γ (rel (op mul x y z) (s 2) id) 139000 := by
  have a : Converts Γ (s 2) false 40 := by
    intro m Δ g _ x v w h
    exact writeSuccessor _ h
  cases mul
  · exact pad (write B (fees false) a v) (by decide)
  · have b : Converts Γ (s 2) true 69040 := by
      intro m Δ g e x v w h
      exact write (x:=v) (y:=x) (z:=w) (B.map e) (fees false) (a.map e) h
    exact pad (write B (fees true) b v) (by decide)

end Arithmetic

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

