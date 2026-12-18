import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGatePair

/-! # Relative functionality of the two graphs used in arithmetic -/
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

private theorem agree (A : Base Γ) (l : Pf Γ (op mul x y a) 0)
    (r : Pf Γ (op mul x y b) 0) : Pf Γ (.eq a b) 23000 := by
  cases mul
  · exact (sameAdd A.facts.data A.facts.compare (x:=x) (y:=y) l.arithmetic r.arithmetic).enlarge
      (by decide) (by decide)
  · exact (sameMul A.facts.data A.facts.compare (x:=x) (y:=y) l.arithmetic r.arithmetic).enlarge
      (by decide) (by decide)

theorem unique (A : Base Γ) (h : Table Γ mul x U R)
    (l : Pf Γ (entry R i a) 0) (r : Pf Γ (entry R i b) 0) :
    Pf Γ (.eq a b) 44000 := by
  have atY (c : Fin n) : price ((entry R i c).imp (op mul x i c)) ≤ K := by
    have s := opSmall mul x i c
    rw [price,depth,AddSeed.entryDepth];unfold K;omega
  let L := op mul x i a
  let M := op mul x i b
  have e := Force.comp (Force.addContext Γ L) (Force.addContext _ M)
  have eq := agree (mul:=mul) (x:=x) (y:=i) (a:=a) (b:=b) (A.map e)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((eq.inlineProof (extra L ((applies h i b).use r (atY b)))).inlineProof
    ((applies h i a).use l (atY a))) (by decide)

theorem functionalTable (A : Base Γ) (h : Table Γ mul x U R) :
    Pf Γ (functional R) 45000 := by
  let T := ((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)
  let L := entry R.succ.succ.succ 2 1
  let J := entry R.succ.succ.succ 2 0
  have fresh {m} (Γ : List (HF.Formula m)) : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ i => List.mem_map_of_mem i
  have e := Force.comp (fresh Γ) (Force.comp (fresh _) (Force.comp (fresh _)
    (Force.comp (Force.addContext T L) (Force.addContext _ J))))
  have z := unique (i:=2) (a:=1) (b:=0) (A.map e) (h.map e)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact z.impI.impI.allI.allI.allI.enlarge
    (by simp only [price,L,J,depth,AddSeed.entryDepth];unfold K;omega) (by decide)

theorem relBinder (P : HF.Formula (n+1)) (U : Fin n) :
    rel (.all P) U id = .all (.imp (.mem 0 U.succ) (rel P U.succ id)) := by
  rw [rel]
  have eq : Fin.cases (0 : Fin (n+1)) (Fin.succ ∘ id) = id := by
    funext i
    exact Fin.cases rfl (fun i => rfl) i
  rw [eq]

theorem relExists (P : HF.Formula (n+1)) (U : Fin n) :
    rel (ex P) U id = Least.refuteAll U (rel P U.succ id) := by
  change rel (.imp (.all (.imp P .bot)) .bot) U id = _
  rw [rel,relBinder]
  rfl

theorem relSize (P : HF.Formula n) (U : Fin n) : depth (rel P U id) ≤ depth P * 2 := by
  induction P with
  | bot | eq | mem => simp only [rel,depth];omega
  | imp a b i j => rw [rel,depth,depth];have u := i U;have v := j U;omega
  | all a i => simp only [relBinder,depth];have u := i U.succ;omega

theorem entryRead (h : Ground Γ U) (lR : Pf Γ (.mem R U) d)
    (lx : Pf Γ (.mem x U) 24) (ly : Pf Γ (.mem y U) 24) :
    Bi Γ (entry R x y) (rel (entry R x y) U id) K (d+600) := by
  let L := HF.Formula.mem 0 U.succ
  let M := HF.Formula.mem 0 R.succ
  let A := andF (ordered x.succ y.succ 0) M
  let B := andF (rel (ordered x.succ y.succ 0) U.succ id) M
  rw [entry,relExists]
  have sm : depth (ordered x.succ y.succ 0) = 19 := rfl
  have sz := relSize (ordered x.succ y.succ 0) U.succ
  have sa : depth A ≤ 1000 := by simp only [A,depth_and,sm,M,depth];omega
  have sb : depth B ≤ 1000 := by simp only [B,depth_and,M,depth];omega
  refine Bi.pad (restrictEx (A:=A) (B:=B) (U:=U) (d:=d+24+150) (e:=519)
    sa sb ?_ ?_) (by omega)
  · have v : Pf (A::Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
    have e := Strong.bind Γ A
    exact lower (x:=R.succ) (y:=0) (h.map e) (carry e lR) (v.right (fit (sa.trans (by decide))))
  · let e := Strong.bind Γ L
    exact (orderedRead (x:=x.succ) (y:=y.succ) (z:=0) (h.map e)
      (carry e lx) (carry e ly) (get List.mem_cons_self)).and (Bi.refl M)

private theorem entryUnique (A : Base Γ) (G : Ground Γ U) (p : Table Γ mul x U R)
    (v : Pf Γ (.mem i U) 24) (w : Pf Γ (.mem a U) 24) (u : Pf Γ (.mem b U) 24) :
    Pf Γ (rel ((entry R i a).imp ((entry R i b).imp (.eq a b))) U id) 44005 := by
  let L := entry R i a
  let J := entry R i b
  have i' := Force.comp (Force.addContext Γ L) (Force.addContext _ J)
  have z := unique (i:=i) (a:=a) (b:=b) (A.map i') (p.map i')
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have h' : Pf Γ (L.imp (J.imp (.eq a b))) 44004 :=
    z.impI.impI.enlarge (by simp only [price,L,J,depth,AddSeed.entryDepth];unfold K;omega) le_rfl
  let F := rel L U id
  let H := rel J U id
  have sf : depth F ≤ 48 := (relSize L U).trans (by simp only [L,AddSeed.entryDepth];decide)
  have sh : depth H ≤ 48 := (relSize J U).trans (by simp only [J,AddSeed.entryDepth];decide)
  have r : Bi Γ (L.imp (J.imp (.eq a b))) (F.imp (H.imp (.eq a b))) K 9614 :=
    (entryRead G p.live v w).imp ((entryRead G p.live v u).imp (Bi.refl (.eq a b)))
  exact r.use h' (by simp only [price,L,J,depth,AddSeed.entryDepth];unfold K;omega)

theorem relativeFunctional (A : Base Γ) (b : Ground Γ U)
    (h : Table Γ mul x U R) : Pf Γ (rel (functional R) U id) 65000 := by
  let X := HF.Formula.mem 0 U.succ
  let Y := HF.Formula.mem 0 U.succ.succ
  let Z := HF.Formula.mem 0 U.succ.succ.succ
  let V := X :: Γ.map (rename Fin.succ)
  let W := Y :: V.map (rename Fin.succ)
  let T := Z :: W.map (rename Fin.succ)
  let i := Strong.bind Γ X
  let j := Strong.bind V Y
  let k := Strong.bind W Z
  let e := Force.comp i (Force.comp j k)
  let G := b.map e
  let p := h.map e
  have v : Pf T (.mem 2 U.succ.succ.succ) 24 := get (.tail _ (.tail _ List.mem_cons_self))
  have w : Pf T (.mem 1 U.succ.succ.succ) 24 := get (.tail _ List.mem_cons_self)
  have u : Pf T Z 24 := get List.mem_cons_self
  let P := (entry R.succ.succ.succ 2 1).imp ((entry R.succ.succ.succ 2 0).imp (.eq 1 0))
  let Q := rel P U.succ.succ.succ id
  have qs : depth Q ≤ 60 := (relSize P U.succ.succ.succ).trans
    (by simp only [P,depth,AddSeed.entryDepth];decide)
  have t : Pf T Q 44005 := entryUnique (A.map e) G p v w u
  rw [functional,relBinder,relBinder,relBinder]
  exact t.impI.allI.impI.allI.impI.allI.enlarge
    (by simp only [price,X,Y,Z,depth];unfold K;omega) (by decide)

end Arithmetic

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

