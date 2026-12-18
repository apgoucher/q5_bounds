import Q5Bounds.Q5.Lower.Frontend.CodeCoordBase

/-! # Ordered pairs from raw unordered pairs

The singleton and the doubleton are chosen separately. The code has
both as its members. The two defining tests read their intersection
and union without assuming extensionality of raw membership.
-/
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof

private abbrev Idx (F : Ctx) := Variable F Kind.raw
variable {F : Ctx} {Γ : Assumptions F} {x y z a b u s t : Idx F}

private abbrev v (i : Idx F) : Raw F := .fvar i
private abbrev eq (i j : Idx F) : Form F := .equal (v i) (v j)
private abbrev mem (i j : Idx F) : Form F := member (v i) (v j)
private abbrev either (u x y : Idx F) := (eq u x).disj (eq u y)

private def common (u z : Idx F) : Form F :=
  ((mem .here (.there z)).imp (mem (.there u) .here)).forallFreeTop Kind.raw

private def someMember (u z : Idx F) : Form F :=
  ((mem .here (.there z)).conj (mem (.there u) .here)).existsFreeTop Kind.raw

private def test (u x y z : Idx F) : Form F :=
  ((common u z).iff (eq u x)).conj ((someMember u z).iff (either u x y))

private theorem readCoord (u : Idx F) (d : Deduction Γ (coord (v x) (v y) (v z)) 0 0) :
    Deduction Γ (test u x y z) 16 1 :=
  (d.allEBound (v u)).enlarge (of_decide_eq_true rfl) le_rfl

private theorem refl (x : Idx F) : Deduction Γ (eq x x) 0 0 :=
  ⟨Proof.eqRefl (v x),le_rfl,le_rfl⟩

variable {k d r e : Nat} {p q : Form F}

private theorem fwd (h : Deduction Γ (p.iff q) k d) :
    Deduction Γ (p.imp q) (max k (formulaRank ((p.iff q).imp (p.imp q)))) (d+1) := by
  obtain ⟨a,ar,ah⟩ := h
  exact ⟨a.forward,(rank_forward a).le.trans (max_le_max ar le_rfl),
    (height_forward a).le.trans (Nat.succ_le_succ ah)⟩

private theorem iffIntro (h : Deduction Γ (p.imp q) k d) (g : Deduction Γ (q.imp p) r e) :
    Deduction Γ (p.iff q)
      (max r (max k (formulaRank ((p.imp q).imp ((q.imp p).imp (p.iff q))))))
      (max e (d+1) + 1) := by
  obtain ⟨a,ar,ah⟩ := h
  obtain ⟨b,br,bh⟩ := g
  exact ⟨.iffI a b,(rank_iffI a b).le.trans (max_le_max br (max_le_max ar le_rfl)),
    (height_iffI a b).le.trans (Nat.succ_le_succ (max_le_max bh (Nat.succ_le_succ ah)))⟩

private theorem first (y : Idx F) (h : Deduction Γ (eq u x) k d) :
    Deduction Γ (either u x y) (max k 2) (d+1) := by
  obtain ⟨a,ar,ah⟩ := h
  exact ⟨.orL a,max_le_max ar le_rfl,Nat.succ_le_succ (max_le ah (Nat.zero_le _))⟩

private theorem second (x : Idx F) (h : Deduction Γ (eq u y) k d) :
    Deduction Γ (either u x y) (max k 2) (d+1) := by
  obtain ⟨a,ar,ah⟩ := h
  exact ⟨.orR a,max_le_max ar le_rfl,Nat.succ_le_succ (max_le ah (Nat.zero_le _))⟩

private theorem splitEq {m n : Nat} (h : Deduction Γ (either u x y) k d)
    (l : Deduction (eq u x :: Γ) p r e) (j : Deduction (eq u y :: Γ) p m n)
    (small : formulaRank p = 0) :
    Deduction Γ p (max k (max r (max m 12))) (max d (max e n) + 4) := by
  obtain ⟨a,ar,ah⟩ := h
  obtain ⟨b,br,bh⟩ := l
  obtain ⟨c,cr,ch⟩ := j
  refine ⟨a.orE b c,?_,?_⟩
  · simp only [orE,Proof.rank,formulaRank,small,eq]
    omega
  · simp only [orE,height]
    omega

private theorem sym (a : Deduction Γ (eq x y) k d) :
    Deduction Γ (eq y x) (max k 4) (d+2) := by
  have h := a.eqSubstBound (.equal (.bvar .here) (.fvar x)) (refl (Γ := Γ) x)
  exact h.enlarge (by change max 0 (max k 4) ≤ _; omega) (by omega)

private theorem trans (a : Deduction Γ (eq x y) k d) (b : Deduction Γ (eq y z) r e) :
    Deduction Γ (eq x z) (max k (max r 4)) (max d (e+1) + 1) :=
  b.eqSubstBound (.equal (.fvar x) (.bvar .here)) a

private theorem cancelSecond (h : Deduction Γ (eq x a) 16 8)
    (f : Deduction Γ (either y a b) 16 8)
    (g : Deduction Γ (either b x y) 16 8) : Deduction Γ (eq y b) 64 64 := by
  have p : Deduction (eq y a :: Γ) (eq y a) 0 0 := .hyp .here
  have q : Deduction (eq b x :: eq y a :: Γ) (eq b x) 0 0 := .hyp .here
  have l := trans (p.weaken (eq b x)) (sym (trans q ((h.weaken (eq y a)).weaken (eq b x))))
  have r : Deduction (eq b y :: eq y a :: Γ) (eq b y) 0 0 := .hyp .here
  have choose := splitEq (g.weaken (eq y a)) l (sym r) rfl
  exact (splitEq f choose (.hyp .here) rfl).enlarge (by decide) (by decide)

set_option maxHeartbeats 650000 in
private theorem decode (x y a b z : Idx F) :
    Deduction Γ ((coord (v x) (v y) (v z)).imp
      ((coord (v a) (v b) (v z)).imp ((eq x a).conj (eq y b)))) 128 96 := by
  let Δ := coord (v a) (v b) (v z) :: coord (v x) (v y) (v z) :: Γ
  have h : Deduction Δ (coord (v x) (v y) (v z)) 0 0 := .hyp (.there .here)
  have g : Deduction Δ (coord (v a) (v b) (v z)) 0 0 := .hyp .here
  have hx : Deduction Δ (eq x a) 16 8 := by
    apply ((fwd (readCoord x g).left).mp ((readCoord x h).left.backward.mp (refl x))).enlarge
    · simp only [common,someMember,formulaRank_all,formulaRank_ex,formulaRank,mem,member]
      decide
    · decide
  have hy : Deduction Δ (either y a b) 16 8 := by
    apply ((fwd (readCoord y g).right).mp
      ((readCoord y h).right.backward.mp (second x (refl y)))).enlarge
    · simp only [common,someMember,formulaRank_all,formulaRank_ex,formulaRank,mem,member]
      decide
    · decide
  have hb : Deduction Δ (either b x y) 16 8 := by
    apply ((fwd (readCoord b h).right).mp
      ((readCoord b g).right.backward.mp (second a (refl b)))).enlarge
    · simp only [common,someMember,formulaRank_all,formulaRank_ex,formulaRank,mem,member]
      decide
    · decide
  apply (hx.andI (cancelSecond hx hy hb)).intro.intro.enlarge
  · simp only [formulaRank,rank_coord]
    decide
  · decide

theorem pairUnique_cost : Deduction Γ (pairUnique F) 1024 1024 := by
  let Δ := liftHyps .raw (liftHyps .raw (liftHyps .raw (liftHyps .raw (liftHyps .raw Γ))))
  have d := decode (Γ := Δ) (.there (.there (.there (.there .here))))
    (.there (.there (.there .here))) (.there (.there .here)) (.there .here) .here
  apply d.allI.allI.allI.allI.allI.enlarge
  · simp only [formulaRank_all,formulaRank,rank_coord,eq]
    decide
  · decide

private abbrev inc (i : Idx F) : Idx (.raw :: F) := .there i

private def upair (x y z : Idx F) : Form F :=
  ((mem .here (inc z)).iff (either .here (inc x) (inc y))).forallFreeTop Kind.raw

private noncomputable def raiseRef (h : Ref Γ p) : Ref (liftHyps .raw Γ) (p.weakenFree Kind.raw) := by
  induction h with
  | here => exact .here
  | there _ ih => exact .there ih

private noncomputable def raisePair (h : Ref Γ (upair x y z)) :
    Ref (liftHyps .raw Γ) (upair (inc x) (inc y) (inc z)) := raiseRef h

private theorem usePair (i : Ref Γ (upair x y z)) (u : Idx F) :
    Deduction Γ ((mem u z).iff (either u x y)) 8 1 :=
  ((Deduction.hyp i).allEBound (v u)).enlarge (of_decide_eq_true rfl) le_rfl

private theorem moveMem (a : Deduction Γ (eq x y) k d) (b : Deduction Γ (mem u x) r e) :
    Deduction Γ (mem u y) (max r (max k 4)) (max e (d+1) + 1) :=
  a.eqSubstBound (.rel .member (.cons (.fvar u) (.cons (.bvar .here) .nil))) b

private theorem singleton (i : Ref Γ (upair x x s)) (h : Deduction Γ (mem u s) k d) :
    Deduction Γ (eq u x) (max k 16) (d+8) := by
  have g := (fwd (usePair i u)).mp h
  apply (splitEq g (.hyp .here) (.hyp .here) rfl).enlarge
  · change max (max k (max 8 4)) (max 0 (max 0 12)) ≤ _
    omega
  · omega

set_option maxHeartbeats 600000 in
private theorem intersection (u : Idx F)
    (i : Ref Γ (upair x x s)) (j : Ref Γ (upair x y t)) (l : Ref Γ (upair s t z)) :
    Deduction Γ ((common u z).iff (eq u x)) 64 64 := by
  have forward : Deduction Γ ((common u z).imp (eq u x)) 32 24 := by
    have h : Deduction (common u z :: Γ) (common u z) 0 0 := .hyp .here
    have allS : Deduction (common u z :: Γ) ((mem s z).imp (mem u s)) 8 1 :=
      (h.allEBound (v s)).enlarge (of_decide_eq_true rfl) le_rfl
    have hs := (usePair (Ref.there (q := common u z) l) s).backward.mp (first t (refl s))
    apply (singleton (.there i) (allS.mp hs)).intro.enlarge <;> exact of_decide_eq_true rfl
  have backward : Deduction Γ ((eq u x).imp (common u z)) 32 24 := by
    let old := eq u x
    let hz := mem .here (inc z)
    let Δ := hz :: liftHyps .raw (old :: Γ)
    have e : Deduction Δ (eq (inc u) (inc x)) 0 0 := .hyp (.there .here)
    have d : Deduction Δ (mem .here (inc z)) 0 0 := .hyp .here
    have ha := (fwd (usePair (.there (raisePair (.there (q := old) l))) .here)).mp d
    have hs := (usePair (.there (raisePair (.there (q := old) i))) (inc u)).backward.mp
      (first (inc x) e)
    have ht := (usePair (.there (raisePair (.there (q := old) j))) (inc u)).backward.mp
      (first (inc y) e)
    have es : Deduction (eq .here (inc s) :: Δ) (eq .here (inc s)) 0 0 := .hyp .here
    have et : Deduction (eq .here (inc t) :: Δ) (eq .here (inc t)) 0 0 := .hyp .here
    have here := splitEq ha (moveMem (sym es) (hs.weaken _)) (moveMem (sym et) (ht.weaken _)) rfl
    apply here.intro.allI.intro.enlarge
    · simp only [old,hz,formulaRank_all,formulaRank,mem,member]
      decide
    · decide
  apply (iffIntro forward backward).enlarge <;> exact of_decide_eq_true rfl

set_option maxHeartbeats 600000 in
private theorem unionTest (u : Idx F)
    (i : Ref Γ (upair x x s)) (j : Ref Γ (upair x y t)) (l : Ref Γ (upair s t z)) :
    Deduction Γ ((someMember u z).iff (either u x y)) 64 64 := by
  have forward : Deduction Γ ((someMember u z).imp (either u x y)) 32 32 := by
    let old := someMember u z
    let hz := (mem .here (inc z)).conj (mem (inc u) .here)
    let Δ := hz :: liftHyps .raw (old :: Γ)
    have w : Deduction (old :: Γ) (hz.existsFreeTop Kind.raw) 0 0 := .hyp .here
    have d : Deduction Δ hz 0 0 := .hyp .here
    have ha := (fwd (usePair (.there (raisePair (.there (q := old) l))) .here)).mp d.left
    have es : Deduction (eq .here (inc s) :: Δ) (eq .here (inc s)) 0 0 := .hyp .here
    have et : Deduction (eq .here (inc t) :: Δ) (eq .here (inc t)) 0 0 := .hyp .here
    have hs := singleton (.there (.there (raisePair (.there (q := old) i))))
      (moveMem es (d.right.weaken _))
    have ht := (fwd (usePair (.there (.there (raisePair (.there (q := old) j)))) (inc u))).mp
      (moveMem et (d.right.weaken _))
    have here := splitEq ha (first (inc y) hs) ht rfl
    apply (w.exE (q := either u x y) here).intro.enlarge
    · simp only [old,hz,someMember,formulaRank_ex,formulaRank,mem,member]
      decide
    · decide
  have backward : Deduction Γ ((either u x y).imp (someMember u z)) 32 24 := by
    let old := either u x y
    have h : Deduction (old :: Γ) old 0 0 := .hyp .here
    have hz := (usePair (Ref.there (q := old) l) t).backward.mp (second s (refl t))
    have ht := (usePair (Ref.there (q := old) j) u).backward.mp h
    let b := (mem .here (inc z)).conj (mem (inc u) .here)
    apply (Deduction.exIBound b.abstractFreeTop (v t) (hz.andI ht)).intro.enlarge
    · simp only [old,b,formulaRank_abstract,formulaRank,mem,member]
      exact of_decide_eq_true rfl
    · decide
  apply (iffIntro forward backward).enlarge <;> exact of_decide_eq_true rfl

private theorem build (i : Ref Γ (upair x x s)) (j : Ref Γ (upair x y t))
    (l : Ref Γ (upair s t z)) :
    Deduction Γ (coord (v x) (v y) (v z)) 128 80 := by
  have f := intersection .here (raisePair i) (raisePair j) (raisePair l)
  have g := unionTest .here (raisePair i) (raisePair j) (raisePair l)
  apply (f.andI g).allI.enlarge <;> exact of_decide_eq_true rfl

private abbrev wish (x y : Idx F) : Form F :=
  (coord (v (inc x)) (v (inc y)) top).existsFreeTop Kind.raw

private abbrev fresh (x y : Idx F) := upair (inc x) (inc y) .here

set_option maxHeartbeats 700000 in
private theorem choose (x y : Idx F) (h : Deduction Γ (RawRelationCodes.unorderedIn F) 5961 d) :
    Deduction Γ ((fresh x y).existsFreeTop Kind.raw) 5961 (d+2) :=
  by
    have a : Deduction Γ (((fresh .here (inc y)).existsFreeTop Kind.raw).forallFreeTop
        Kind.raw) 5961 (d+1) := (h.allEBound (v y)).enlarge (of_decide_eq_true rfl) le_rfl
    apply (a.allE (v x)).enlarge
    · simp only [fresh,upair,formulaRank_all,formulaRank_ex,formulaRank,either,eq,mem,member]
      decide
    · exact le_rfl

private theorem join (h : Deduction Γ (RawRelationCodes.unorderedIn F) 5961 162)
    (i : Ref Γ (upair x x s)) (j : Ref Γ (upair x y t)) :
    Deduction Γ (wish x y) 6000 180 := by
  let Δ := fresh s t :: liftHyps .raw Γ
  have d : Deduction Δ (coord (v (inc x)) (v (inc y)) top) 128 80 :=
    build (.there (raisePair i)) (.there (raisePair j)) .here
  obtain ⟨a,ar,ah⟩ := d
  have w : Deduction Δ ((wish x y).weakenFree Kind.raw) 128 81 := by
    refine ⟨a.exIHere,?_,?_⟩
    · erw [rank_exIHere,rank_coord]
      exact max_le ar (by decide)
    · erw [height_exIHere]
      exact Nat.succ_le_succ ah
  apply ((choose s t h).exE (q := wish x y) w).enlarge
  · simp only [wish,formulaRank_ex,rank_coord,fresh,upair,formulaRank_all,formulaRank,
      either,eq,mem,member]
    decide
  · decide

private theorem doubleton (y : Idx F) (h : Deduction Γ (RawRelationCodes.unorderedIn F) 5961 160)
    (i : Ref Γ (upair x x s)) : Deduction Γ (wish x y) 6000 200 := by
  have k : Deduction (fresh x y :: liftHyps .raw Γ)
      (RawRelationCodes.unorderedIn (.raw :: F)) 5961 162 := (h.lift .raw).weaken _
  have d := join (x := inc x) (y := inc y) (t := .here) k (.there (raisePair i)) .here
  apply ((choose x y h).exE (q := wish x y) d).enlarge
  · simp only [wish,formulaRank_ex,rank_coord,fresh,upair,formulaRank_all,formulaRank,
      either,eq,mem,member]
    decide
  · decide

private theorem code (x y : Idx F) (h : Deduction Γ (RawRelationCodes.unorderedIn F) 5961 158) :
    Deduction Γ (wish x y) 6000 220 := by
  have k : Deduction (fresh x x :: liftHyps .raw Γ)
      (RawRelationCodes.unorderedIn (.raw :: F)) 5961 160 := (h.lift .raw).weaken _
  have d := doubleton (x := inc x) (s := .here) (inc y) k .here
  apply ((choose x x h).exE (q := wish x y) d).enlarge
  · simp only [wish,formulaRank_ex,rank_coord,fresh,upair,formulaRank_all,formulaRank,
      either,eq,mem,member]
    decide
  · decide

theorem pairAll_cost (h : Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 156) :
    Deduction Γ (pairAll F) 6000 1500 := by
  have k : Deduction (liftHyps .raw (liftHyps .raw Γ))
      (RawRelationCodes.unorderedIn (.raw :: .raw :: F)) 5961 158 := by
    cases F <;> exact (h.lift .raw).lift .raw
  apply (code (.there .here) .here k).allI.allI.enlarge
  · simp only [wish,formulaRank_ex,formulaRank_all,rank_coord]
    decide
  · decide

end Q5Bounds.Frontend.CodeInduction.Quot
