import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullAtom
import Q5Bounds.Q5.Lower.Frontend.CodeCheckRankLevels

/-! # Rank and index bounds of a singleton condition

Only the one row can occur. At each regular level, either it lies
below the level and can be bounded one stage above the ranks of its
members, or there are no relevant rows. A coordinate test likewise
has at most one possible index. -/
set_option pp.maxSteps 500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.Insert
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get ap pad carry comp)
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (inLevelF dep_in coordinateF regularF)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF)
open Prepared.Bearing.HeadSite.Five.Mixing (supportLayer supportLimit)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {z t σ θ b i y a : Fin n} {P Q : HF.Formula n}

private theorem resolve (u : Pf (P :: Γ) Q d) (v : Pf (P.imp .bot :: Γ) Q e)
    (a : depth P ≤ 430) (b : depth Q ≤ 430) : Pf Γ Q (max d e + 24) := by
  let t := Q.imp .bot
  have k : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have no := ((Order.extra P k).mp (u.weaken (Θ:=P :: t :: Γ) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    exact .tail _ (.tail _ hr)))).impI
  have bad := k.mp ((v.impI.weaken (Θ:=t :: Γ) (fun _ i => .tail _ i)).mp no)
  apply bad.impI.classical.enlarge
  · simp only [t,price,depth,K]; omega
  · omega

private theorem startFullRank (reg : Pf Γ (regularF θ) 24) : Hit Γ (ex (.mem 0 θ.succ)) 72 := by
  have h := Hit.mk reg (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at h
  exact h.right.left

private theorem transportLevel (E : EqEnv Γ) (i : Pf Γ (.eq z t) d)
    (h : Pf Γ (inLevelF z θ) e) : Pf Γ (inLevelF t θ) (max d e+6000) := by
  have same : ∀ j, Pf Γ (.eq (two z θ j) (two t θ j)) (d+2) :=
    Fin.cases (pad i (by omega)) (Fin.cases (pad (E.refl θ) (by omega)) fun h => h.elim0)
  have sm := dep_in (0 : Fin 2) 1
  have v := E.substitute _ (sm.trans (by decide)) (two z θ) (two t θ) same
  rw [renIn,renIn] at v
  exact pad (ap v h) (by omega)

private theorem carrySingle (h : Force.extend f Γ Δ) (s : Pf Γ (doubleton z z t) 0) :
    Pf Δ (doubleton (f z) (f z) (f t)) 0 := carry h s

private theorem carryRow (h : Force.extend f Γ Δ) (r : Pf Γ (rowF z σ i y a) 0) :
    Pf Δ (rowF (f z) (f σ) (f i) (f y) (f a)) 0 := carry h r

private theorem atRank (E : EqEnv Γ) (s : Pf Γ (doubleton z z t) 0)
    (m : Pf Γ (.mem b θ) 24)
    (u : Pf Γ ((inLevelF z θ).imp (inLevelF z b)) (2^102)) :
    Goal Γ (ranks t θ) (2^103) := by
  let M := HF.Formula.mem 0 t.succ
  let L := inLevelF 0 θ.succ
  let Ξ := L :: M :: Γ.map (rename Fin.succ)
  have h := comp (added M Γ) (Force.addContext _ L)
  have pair : Pf Ξ (doubleton z.succ z.succ t.succ) 0 := carry h s
  have eq := singletonOut (w:=0) (pad pair (by decide)) (get (d:=0) (.tail _ List.mem_cons_self))
  have zθ := transportLevel (E.map h) eq (θ:=θ.succ) (get (d:=0) List.mem_cons_self)
  have k := carry h u
  rw [rename,renIn,renIn] at k
  have zb := transportLevel (E.map h) ((E.map h).symm eq) (ap k zθ)
  refine Goal.raise (Goal.witness (P:=andF (.mem 0 θ.succ) (rank t.succ θ.succ 0)) (d:=2^102+7000) b ?_) (by decide)
  rw [Line.rename_and,renRank]
  exact ((done m).leftRight (done zb).imp.imp.all).raise (by decide)

private theorem fromImpossible (no : Pf Γ (P.imp .bot) 0) (sp : depth P ≤ 430) (sq : depth Q ≤ 430) :
    Pf Γ (P.imp Q) 24 := by
  have bad := ap (Order.extra P no) (get (d:=0) List.mem_cons_self)
  apply (Order.extra (Q.imp .bot) bad).impI.classical.impI.enlarge
  · simp only [price,K,depth]; omega
  · omega

private theorem ranksSmall (t θ : Fin n) : depth (ranks t θ) ≤ 100 := by
  have a := dep_in (0 : Fin (n+2)) θ.succ.succ
  have b := dep_in (0 : Fin (n+2)) (Fin.succ 0)
  simp only [ranks,rank,depth_ex,depth_and,depth]
  omega

private theorem ranksAt (G : Ground Γ) (s : Pf Γ (doubleton z z t) 0)
    (reg : Pf Γ (regularF θ) 24) : Pf Γ (ranks t θ) (2^110) := by
  let P := inLevelF z θ
  let N := P.imp .bot
  have hP : depth P ≤ 430 := Order.Compose.small (dep_in ..)
  have hQ : depth (ranks t θ) ≤ 430 := Order.Compose.small (ranksSmall ..)
  refine pad (resolve (d:=2^106) (e:=2^106) ?_ ?_ hP hQ) (by decide)
  · have g := G.push P
    have reg₁ := Order.extra P reg
    have u := lowerOfIn (g.uniformAt (ordOfReg reg₁)) (x:=z) (get (d:=0) List.mem_cons_self)
    have v := Hit.mk u (Order.Compose.small (lowerDepth ..))
    let V := andF (.mem 0 θ.succ) (bounded z.succ 0)
    have k := added V (P :: Γ)
    have r := carry k reg₁
    rw [renReg] at r
    have bigger := supportLimit r v.opened.left.pf
    let B := andF (.mem 1 0) (.mem 0 θ.succ.succ)
    have j := added B (V :: (P :: Γ).map (rename Fin.succ))
    have jr := carry j r
    rw [renReg] at jr
    have both := comp k j
    have lay := supportLayer (g.map both) jr bigger.opened.right.pf
    have per := carry j v.opened.right.pf
    rw [renBounded] at per
    have low := lowerOfBound bigger.opened.left.pf per
    have inside := fromLower lay.ground lay.ordinal lay.existsLevel low
    have good : Pf (B :: (V :: (P :: Γ).map (rename Fin.succ)).map (rename Fin.succ))
        ((inLevelF z.succ.succ θ.succ.succ).imp (inLevelF z.succ.succ 0)) (2^102) := by
      refine pad ((done (Order.extra (inLevelF z.succ.succ θ.succ.succ) inside)).imp ?_) (by decide)
      rw [depth]
      have a := dep_in z.succ.succ θ.succ.succ
      have b := dep_in z.succ.succ 0
      omega
    refine pad (v.elim (e:=2^105) ?_ hQ) (by decide)
    rw [ranks,Line.rename_ex,Line.rename_and,renRank]
    refine Goal.raise (bigger.elim (e:=2^103) ?_) (by decide)
    rw [Line.rename_ex,Line.rename_and,renRank]
    exact atRank ((G.equality.push P).map both) (carrySingle both (Order.extra P s))
      bigger.opened.right.pf good
  · have w := startFullRank (Order.extra N reg)
    have j := added (.mem 0 θ.succ) (N :: Γ)
    have no : Pf (N :: Γ) (P.imp .bot) 0 := get List.mem_cons_self
    have k := carry j no
    unfold P at k
    simp only [rename,renIn] at k
    refine pad (w.elim (e:=2^103) ?_ hQ) (by decide)
    rw [ranks,Line.rename_ex,Line.rename_and,renRank]
    exact atRank ((G.push N).map j).equality (carrySingle j (Order.extra N s)) (pad w.opened.pf (by decide))
      (pad (fromImpossible k (Order.Compose.small (dep_in ..)) (Order.Compose.small (dep_in ..))) (by decide))

theorem singletonRanks (G : Ground Γ) (s : Pf Γ (doubleton z z t) 0) :
    Pf Γ (allRanks t) (2^120) := by
  have j := added (regularF 0) Γ
  have ans := ranksAt (G.map j) (carrySingle j s) (θ:=0) (get List.mem_cons_self)
  refine pad ((done ans).imp.all ?_) (by decide)
  rw [depth,depth]
  have a := regDepth (0 : Fin (n+1))
  have b := ranksSmall t.succ (0 : Fin (n+1))
  omega

theorem singletonLevel {H : Fin n} (k : Decide.CheckRank.Frame Γ θ H)
    (s : Pf Γ (doubleton z z t) 0) (vz : Pf Γ (inLevelF z θ) (2^148)) :
    Pf Γ (inLevelF t θ) (2^149) := by
  have bounds : Hit Γ (ranks t θ) (2^110) :=
    ⟨ranksAt k.ground s k.reg,Order.Compose.small (ranksSmall ..)⟩
  let A := andF (.mem 0 θ.succ) (rank t.succ θ.succ 0)
  have h := added A Γ
  have old := k.map h
  have pair := pad (carrySingle h s) (show 0 ≤ 48 by decide)
  have inside := old.ground.equality.leftMem pair
  have lim := old.below bounds.opened.left.pf
  have row := bounds.opened.right.atSlot z.succ
  simp only [rename,renIn] at row
  have oldZ := Rank.carryIn h vz
  have below := ((row.ap inside).ap oldZ).pf
  have mem := old.into bounds.opened.left.pf (Rank.boundedDouble lim pair below below)
  refine pad (bounds.elim (p:=inLevelF t θ) (e:=2^148+1000) ?_ (Order.Compose.small (dep_in ..))) (by decide)
  rw [renIn]
  exact (done (inOfMem old.lev mem)).raise (by decide)

private theorem atIndex {j u v : Fin n} (E : EqEnv Γ) (s : Pf Γ (doubleton z z t) 0)
    (row : Pf Γ (rowF z σ i y a) 0) (ix : Pf Γ (.mem i σ) 0)
    (next : Pf Γ ((HF.Formula.mem i θ).imp (.mem i b)) 256)
    (h : Pf Γ (hasF t θ j u v) 0) : Pf Γ (.mem j b) 6600 := by
  let P := andF (.mem 0 t.succ) (rowF 0 θ.succ j.succ u.succ v.succ)
  have k := added P Γ
  have a' : Hit Γ (ex P) 0 := ⟨h,of_decide_eq_true rfl⟩
  refine pad (a'.elim (p:=.mem j b) (e:=6192) ?_ (of_decide_eq_true rfl)) (by decide)
  apply done
  refine compareRow (d:=6000) (x:=0) (τ:=θ.succ) (j:=j.succ) (u:=u.succ) (b:=v.succ)
    (E.map k) (carrySingle k s) (carryRow k row)
    a'.opened.left.pf a'.opened.right.pf (of_decide_eq_true rfl) ?_
  intro m Δ f j' et ei _
  have kj := comp k j'
  have e := E.map kj
  have lt := ap (e.mem (e.refl _) (e.symm et)) (carry kj ix)
  have lt' := ap (carry kj next) lt
  exact pad (ap (e.mem (e.symm ei) (e.refl _)) lt') (by decide)

private theorem idxOf (E : EqEnv Γ) (s : Pf Γ (doubleton z z t) 0)
    (row : Pf Γ (rowF z σ i y a) 0) (ix : Pf Γ (.mem i σ) 0)
    (m : Pf Γ (.mem b θ) 24) (next : Pf Γ ((HF.Formula.mem i θ).imp (.mem i b)) 256) :
    Goal Γ (Order.Compose.indices t θ) 6700 := by
  let p := hasF t.succ.succ.succ θ.succ.succ.succ 2 1 0
  have k := comp (comp (up Γ) (up _)) (added p _)
  have r := atIndex (j:=2) (u:=1) (v:=0) (θ:=θ.succ.succ.succ) (b:=b.succ.succ.succ)
    (E.map k) (carrySingle k s) (carryRow k row) (carry k ix) (carry k next) (get List.mem_cons_self)
  refine Goal.raise (Goal.witness (P:=andF (.mem 0 θ.succ)
    (idx t.succ θ.succ 0)) (d:=6650) b ?_) (by decide)
  rw [Line.rename_and,renIdx]
  exact ((done m).leftRight (done r).imp.all.all.all).raise (by decide)

private theorem indicesAt (E : EqEnv Γ) (s : Pf Γ (doubleton z z t) 0)
    (row : Pf Γ (rowF z σ i y a) 0) (ix : Pf Γ (.mem i σ) 0)
    (reg : Pf Γ (regularF θ) 24) : Pf Γ (Order.Compose.indices t θ) 7000 := by
  let P := HF.Formula.mem i θ
  let N := P.imp .bot
  have hQ : depth (Order.Compose.indices t θ) ≤ 430 := of_decide_eq_true rfl
  refine pad (resolve (P:=P) (d:=6800) (e:=6800) ?_ ?_ (of_decide_eq_true rfl) hQ) (by decide)
  · have w := supportLimit (Order.extra P reg) (β:=i) (get List.mem_cons_self)
    have k := comp (Force.addContext Γ P) (added (andF (.mem i.succ 0) (.mem 0 θ.succ)) _)
    refine pad (w.elim (e:=6700) ?_ hQ) (by decide)
    rw [Order.Compose.indices,Line.rename_ex,Line.rename_and,renIdx]
    exact idxOf (E.map k) (carrySingle k s) (carryRow k row) (carry k ix) w.opened.right.pf
      (pad ((done (Order.extra (.mem i.succ θ.succ) w.opened.left.pf)).imp (of_decide_eq_true rfl)) (by decide))
  · have w := startFullRank (Order.extra N reg)
    have k := comp (Force.addContext Γ N) (added (.mem 0 θ.succ) _)
    have no : Pf (.mem 0 θ.succ :: (N :: Γ).map (rename Fin.succ)) (rename Fin.succ N) 0 :=
      carry (added (.mem 0 θ.succ) _) (get List.mem_cons_self)
    refine pad (w.elim (e:=6700) ?_ hQ) (by decide)
    rw [Order.Compose.indices,Line.rename_ex,Line.rename_and,renIdx]
    exact idxOf (E.map k) (carrySingle k s) (carryRow k row) (carry k ix) (pad w.opened.pf (by decide))
      (pad (fromImpossible (P:=.mem i.succ θ.succ) no (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide))

theorem singletonIndices (G : Ground Γ) (s : Pf Γ (doubleton z z t) 0)
    (row : Pf Γ (rowF z σ i y a) 0) (ix : Pf Γ (.mem i σ) 0) :
    Pf Γ (allIndices t) (2^120) := by
  have j := added (coordinateF 0) Γ
  have ans := indicesAt (G.equality.map j) (carrySingle j s) (carryRow j row) (carry j ix)
    (regularAt (t:=0) (get List.mem_cons_self))
  refine pad ((done ans).imp.all ?_) (by decide)
  rw [depth,depth]
  have a := GraphKit.Orders.dep_coord (0 : Fin (n+1))
  have b : depth (Order.Compose.indices t.succ 0) ≤ 100 := of_decide_eq_true rfl
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.Insert
end
