import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleStep
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialPositive

/-! # Existence of a positive common multiple through a given length

The induction assertion keeps a witness to positivity and all
divisibility statements together. We use 1 at length zero and multiply
by the next length at each successor.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

def Nonzero (M : Fin n) : HF.Formula n := ex (andF (empty 0) (.mem 0 M.succ))

def existsCommon (l : Fin n) :=
  ex (andF (number 0) (andF (Nonzero 0) (Common l.succ 0)))

theorem Nonzero.map (f : Fin n → Fin m) :
    rename f (Nonzero M) = Nonzero (f M) := rfl

theorem Nonzero.size (M : Fin n) : depth (Nonzero M) ≤ 20 := of_decide_eq_true rfl

theorem existsCommon.map (f : Fin n → Fin m) :
    rename f (existsCommon l) = existsCommon (f l) := by
  rw [existsCommon,Line.rename_ex,Line.rename_and,Line.rename_number,
    Line.rename_and,Nonzero.map,Common.map]
  rfl

theorem existsCommon.size (l : Fin n) : depth (existsCommon l) ≤ 250 := by
  have hc := Common.size l.succ 0
  have hn := Nonzero.size (0 : Fin (n+1))
  rw [existsCommon,depth_ex,depth_and,depth_and,AddAdvance.numDepth]
  omega

theorem Nonzero.intro (h : Pf Γ (empty i) 24) (m : Pf Γ (.mem i M) d) :
    Pf Γ (Nonzero M) (max 24 d + 36) := by
  have b : Build Γ (Nonzero M) AddSeed.K (max 24 d + 36) := by
    unfold Nonzero
    apply Build.one (d:=max 24 d + 24) i
    rw [Line.rename_and]
    exact (done h).and (done m)
  exact b (fit ((Nonzero.size ..).trans (by decide)))

theorem existsCommon.intro (nm : Pf Γ (number M) 512) (b : Pf Γ (Nonzero M) d)
    (h : Pf Γ (Common i M) e) : Pf Γ (existsCommon i) (max 512 (max d e+24)+36) := by
  have t : Build Γ (existsCommon i) AddSeed.K (max 512 (max d e + 24) + 36) := by
    unfold existsCommon
    apply Build.one (d:=max 512 (max d e + 24)+24) M
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Nonzero.map,Common.map]
    exact (done nm).and ((done b).and (done h))
  exact t (fit ((existsCommon.size ..).trans (by decide)))

theorem existsCommon.start (A : Base Γ) (ez : Pf Γ (empty i) 24) (ni : Pf Γ (number i) 512) :
    Pf Γ (existsCommon i) 1000 := by
  refine pad (Values.pickSucc (p:=existsCommon i) (e:=700) A.facts.data ni
    ((existsCommon.size ..).trans (by decide)) ?_) (by decide)
  intro m Δ f k v nv t
  rw [existsCommon.map]
  have m := AddAdvance.selfMember (A.map k).facts.data.basis.env (pad t (by decide))
  have ez' : Pf Δ (empty (f i)) 24 := carry k ez
  exact pad (existsCommon.intro (pad nv (by decide)) (Nonzero.intro ez' m)
    (Common.empty ez' v)) (by decide)

private theorem remains (A : Base Γ) (ni : Pf Γ (number i) 512)
    (s : Pf Γ (successor i j) 24) (m : Pf Γ (Nonzero M) 0) (p : Pf Γ (prodF j M v) 0) :
    Pf Γ (Nonzero v) (2^227+160) := by
  let R := andF (empty 0) (.mem 0 M.succ)
  let Θ := R :: Γ.map (rename Fin.succ)
  let P := HF.Formula.mem 0 M.succ
  have e := Force.comp (bind Γ R) (Force.addContext Θ P)
  have w : Pf Θ R 0 := get List.mem_cons_self
  have t := positive (z:=0) (A.map e) (Values.num e ni) (Values.succMap e s)
    (Unpair.prodMap e p) (get List.mem_cons_self)
  have u := t.inlineProof (w.right (of_decide_eq_true rfl))
  have b := Nonzero.intro (w.left (of_decide_eq_true rfl)) u
  exact pad (m.exE (p:=R) (q:=Nonzero v) b
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem advance (A : Base Γ) (ni : Pf Γ (number i) 512)
    (nj : Pf Γ (number j) 512) (s : Pf Γ (successor i j) 24)
    (nm : Pf Γ (number M) 512) (m : Pf Γ (Nonzero M) 0) (h : Pf Γ (Common i M) 0) :
    Pf Γ (existsCommon j) (2^228+1000) := by
  refine pad (Values.pick (p:=existsCommon j) (e:=2^228+850) Values.mulSize
    (A.facts.data.mulAt nj nm) ((existsCommon.size ..).trans (by decide)) ?_) (by decide)
  intro n' Δ f ext v nv t
  rw [existsCommon.map]
  let P := prodF (f j) (f M) v
  have r := Force.comp ext (Force.addContext Δ P)
  have u := carry r h
  rw [Common.map] at u
  have a : Pf (P::Δ) P 0 := get List.mem_cons_self
  have mm : Pf (P::Δ) (Nonzero (f M)) 0 := carry r m
  have b := remains (A.map r) (Values.num r ni) (Values.succMap r s) mm a
  have c := Common.next (A.map r) (Values.num r nm) (Values.succMap r s) u a
  exact pad ((existsCommon.intro (pad (extra P nv) (by decide)) b c).inlineProof t) (by decide)

theorem existsCommon.next (A : Base Γ) (ni : Pf Γ (number i) 512)
    (nj : Pf Γ (number j) 512) (s : Pf Γ (successor i j) 24)
    (w : Pf Γ (existsCommon i) 0) : Pf Γ (existsCommon j) (2^228+1300) := by
  let N := number (0 : Fin (n+1))
  let B := Nonzero (0 : Fin (n+1))
  let H := Common i.succ 0
  let R := andF N (andF B H)
  let Θ := R :: Γ.map (rename Fin.succ)
  have e := Force.comp (bind Γ R)
    (Force.comp (Force.addContext Θ B) (Force.addContext (B::Θ) H))
  have ur : Pf Θ R 0 := get List.mem_cons_self
  have db : depth B ≤ 20 := Nonzero.size ..
  have dh : depth H ≤ 220 := Common.size ..
  have r : price R ≤ AddSeed.K := fit (by rw [show R = andF N (andF B H) by rfl,
    depth_and,depth_and,show depth N = 19 by rfl]; omega)
  have rc : price (andF B H) ≤ AddSeed.K := fit (by rw [depth_and];omega)
  have v := advance (M:=0) (A.map e) (Values.num e ni) (Values.num e nj) (Values.succMap e s)
    (pad (extra H (extra B (ur.left r))) (by decide)) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have a := ur.right r
  have q := (v.inlineProof (extra B (a.right rc))).inlineProof (a.left rc)
  have use : Pf Θ (rename Fin.succ (existsCommon j)) (2^228+1096) := by
    rw [existsCommon.map]
    exact q
  exact pad (w.exE (p:=R) (q:=existsCommon j) use
    (room ((existsCommon.size ..).trans (by decide)))
    (room ((existsCommon.size ..).trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
