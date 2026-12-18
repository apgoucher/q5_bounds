import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftSpec
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftLive

/-! # The graph of free variables after generalisation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {i T N a z x U L h τ : Fin n}

open Rejection.Trail (Fits done)
open Strong (carry extra bind)
variable {s t g p v b y j : Fin n} {P : HF.Formula n}

theorem graphIntro
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i a x, Pf Δ (number i) 512 → Pf Δ (tagged 1 a i) 0 →
      Pf Δ (iffF (entry (f s) a x) (andF (.mem i (f N))
        (shiftValue (f T) (f τ) (f h) i x))) d) :
    Pf Γ (shiftGraph T τ h N s) (d+16) := by
  let P := number (0 : Fin (n+1))
  let Q := tagged 1 (0 : Fin (n+2)) 1
  let Δ := Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have e : Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have j := Force.comp (bind Γ P) (Force.comp (bind (P :: Γ.map (rename Fin.succ)) Q) e)
  have u : Pf (Δ.map (rename Fin.succ)) (number 2) 512 := by
    have w : Pf (P :: Γ.map (rename Fin.succ)) P 512 := get List.mem_cons_self
    have r := carry (Force.comp (bind _ Q) e) w
    rw [show P = number 0 from rfl,Line.rename_number] at r
    exact r
  have q : Pf (Δ.map (rename Fin.succ)) (tagged 1 1 2) 0 :=
    MP.Tag.mapTag e (k:=1) (c:=0) (x:=1) (get List.mem_cons_self)
  exact (done (body j 2 1 0 u q)).all.imp.all.imp.all ((shiftGraphDepth ..).trans (by decide))

theorem assignIntro (l : Pf Γ (.mem a U) 10000)
    (r : Pf Γ (marked a) 512) (g : Pf Γ (shiftGraph T τ h N a) d) :
    Pf Γ (assignAt U T τ h N) (max 10000 (max 512 d + 24) + 36) := by
  apply Fits.some a _ ((assignSize ..).trans (by decide))
  rw [fieldsMap]
  exact (done l).and ((done r).and (done g))

theorem splitAssignment {e : Nat} (q : Pf Γ (assignAt U T τ h N) e) (size : depth P ≤ 1000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ a, Pf Δ (.mem a (f U)) 0 → Pf Δ (marked a) 0 →
        Pf Δ (shiftGraph (f T) (f τ) (f h) (f N) a) 0 → Pf Δ (rename f P) d) :
    Pf Γ P (max e d+300) := by
  let A := assignFields U.succ T.succ τ.succ h.succ N.succ 0
  let G := shiftGraph T.succ τ.succ h.succ N.succ 0
  let M := marked (0 : Fin (n+1))
  let H := HF.Formula.mem 0 U.succ
  let Δ := A :: Γ.map (rename Fin.succ)
  have r : Pf Δ A 0 := get List.mem_cons_self
  have t : price A ≤ Strong.K := fit ((assignFieldsSize ..).trans (by decide))
  have s : price (andF M G) ≤ Strong.K := fit (by
    have := markedDepth (0 : Fin (n+1))
    have := shiftGraphDepth T.succ τ.succ h.succ N.succ 0
    rw [depth_and]; unfold M G; omega)
  have w := r.right t
  have i := Force.comp (bind Γ A) (Force.comp (Force.addContext Δ H)
    (Force.comp (Force.addContext (H :: Δ) M) (Force.addContext (M :: H :: Δ) G)))
  have k := go i 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have c := (r.left t).cut ((extra H (w.left s)).cut ((extra M (extra H (w.right s))).cut k))
  refine pad (q.exE (q:=P) (e:=d+220) ?_ (room ((assignSize ..).trans (by decide)))
    (room (size.trans (by decide)))) (by omega)
  apply c.enlarge
  · have := markedDepth (0 : Fin (n+1))
    have := shiftGraphDepth T.succ τ.succ h.succ N.succ 0
    simp only [price,Strong.K,depth_rename,depth] 
    omega
  · omega

open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open Rejection.Trail.Native (casesAt)
open HistoryAgreement.Graph (Ground)
open private AddSeed.scope AddSeed.scopeEnv AddSeed.scopeMem AddSeed.witnesses
  AddSeed.openOrdered AddSeed.partsOf from Q5Bounds.Q5.Lower.Frontend.CodeAddSeedCompare

private theorem hasMemberSeed (E : AddSeed.Env Γ) (o : AddSeed.Pf Γ (ordered a x p) 24) :
    AddSeed.Pf Γ (ex (.mem 0 p.succ)) 188 := by
  let Δ := AddSeed.scope Γ a x p
  have A : AddSeed.Parts Δ a.succ.succ x.succ.succ p.succ.succ 1 0 :=
    AddSeed.partsOf List.mem_cons_self
  have r : AddSeed.Pf Δ (.mem 0 p.succ.succ) 80 :=
    (AddSeed.scopeEnv E a x p).rightMem A.outer
  have u : AddSeed.Pf Δ (ex (.mem 0 p.succ.succ.succ)) 92 :=
    Deriv.exI 0 r (of_decide_eq_true rfl)
  exact AddSeed.openOrdered (p:=ex (.mem 0 p.succ)) o u (of_decide_eq_true rfl) (by decide)

private theorem hasMember (E : AddSeed.Env Γ) (o : Pf Γ (ordered a x p) 24) :
    Pf Γ (ex (.mem 0 p.succ)) 212 := by
  have q := hasMemberSeed (E.push (ordered a x p)) (a:=a) (x:=x) (p:=p)
      (AddSeed.get List.mem_cons_self)
  exact pad ((q.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof o) (by decide)

private theorem vacant (E : AddSeed.Env Γ) (k : Pf Γ (insertAt z z g) 0)
    (e : Pf Γ (empty z) 24) (o : Pf Γ (ordered a x p) 24)
    (m : Pf Γ (.mem p g) 24) : Pf Γ .bot 500 := by
  let D := orF (.mem p z) (.eq p z)
  have i : Pf Γ D 27 := ap ((Lookup.member k p).left (of_decide_eq_true rfl)) m
  refine pad ((casesAt (P:=.mem p z) (R:=.eq p z) (Q:=.bot) (d:=420)
      (get (Γ:=D :: Γ) List.mem_cons_self) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) ?_ ?_).inlineProof i) (by decide)
  · have u : Pf Γ (.imp (.mem p z) .bot) 26 := (e.allE p).enlarge (of_decide_eq_true rfl) le_rfl
    exact pad (ap (extra _ (extra D u)) (get (d:=0) List.mem_cons_self)) (by decide)
  · let Δ := HF.Formula.eq p z :: D :: Γ
    let A := HF.Formula.mem (0 : Fin (n+1)) p.succ
    let Θ := A :: Δ.map (rename Fin.succ)
    have j : Force.extend Fin.succ Γ Θ := Force.comp (Force.addContext Γ D)
      (Force.comp (Force.addContext (D :: Γ) (.eq p z)) (bind Δ A))
    have l : Pf Θ (.eq p.succ z.succ) 0 :=
      carry (bind Δ A) (get (p:=.eq p z) List.mem_cons_self)
    have y := E.toEqEnv.map j
    have c := Order.AtRank.mem (by decide) y (Order.AtRank.refl (by decide) y 0) l
    have b : Pf Θ (empty z.succ) 24 := carry j e
    have u : Pf Θ (.imp (.mem 0 z.succ) .bot) 26 :=
      (b.allE 0).enlarge (of_decide_eq_true rfl) le_rfl
    have bad : Pf Θ .bot 300 := pad (ap u (ap c (get (d:=0) List.mem_cons_self))) (by decide)
    exact pad ((extra (.eq p z) (extra D (hasMember E o))).exE
      (q:=.bot) bad (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem vacPoint (G : Ground Γ U) (k : Pf Γ (insertAt z z g) 0)
    (e : Pf Γ (empty z) 24) (T τ h i a x : Fin n) :
    Pf Γ (iffF (entry g a x) (andF (.mem i z) (shiftValue T τ h i x))) 1000 := by
  let L := entry g a x
  let R := andF (.mem i z) (shiftValue T τ h i x)
  have d : depth R ≤ 400 := by
    have := shiftTight T τ h i x
    unfold R; rw [depth_and,depth]; omega
  have u : Pf (L :: Γ) .bot 548 := by
    refine Lookup.openEntry (d:=500) (P:=.bot) (g:=g) (s:=a) (a:=x)
      (get (d:=0) List.mem_cons_self) (of_decide_eq_true rfl) ?_
    intro m Δ f j p o q
    have r := Force.comp (Force.addContext Γ L) j
    exact vacant (G.map r).env (z:=f z) (g:=f g) (carry r k) (carry r e) o q
  have v : Pf (R :: Γ) .bot 27 := by
    have t : Pf Γ (.imp (.mem i z) .bot) 26 := (e.allE i).enlarge (of_decide_eq_true rfl) le_rfl
    have h : Pf (R :: Γ) R 0 := get List.mem_cons_self
    exact ap (extra R t) (h.left (fit (d.trans (by decide))))
  have rl := (extra (R.imp .bot) u).impI.classical
  have rr := (extra (L.imp .bot) v).impI.classical
  have p : Pf (L :: Γ) R 900 := by
    apply rl.enlarge _ (by decide)
    simp only [price,Strong.K,depth]; omega
  have q : Pf (R :: Γ) L 900 := by
    apply rr.enlarge _ (by decide)
    simp only [price,Strong.K,depth,L,entryDepth]; decide
  have w : depth (iffF L R) ≤ 800 := by rw [DecoderLookup.iffDepth]; unfold L; rw [entryDepth]; omega
  exact pad ((done p).imp.and (done q).imp (w.trans (by decide))) (by decide)

private theorem markedStart (E : Order.EqEnv Γ) (e : Pf Γ (empty z) 24)
    (k : Pf Γ (insertAt z z a) 0) : Pf Γ (marked a) 512 := by
  have q : Pf Γ (orF (.mem z z) (.eq z z)) 4 :=
    Fits.right _ (done (Order.AtRank.refl (by decide) E z)) (of_decide_eq_true rfl)
  have m := ap ((Lookup.member k z).right (of_decide_eq_true rfl)) q
  refine pad (Fits.some (a:=andF (empty 0) (.mem 0 a.succ)) (d:=51) z ?_
    ((markedDepth a).trans (by decide))) (by decide)
  exact (done e).and (done m)

theorem numLive (G : Ground Γ U) (nz : Pf Γ (number z) 512) :
    Pf Γ (.mem z U) 8192 := by
  have r := G.closed
  have d : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and,Line.rename_and] at r d
  have f := r.right (fit (by omega))
  rw [depth_and] at d
  have l : Pf Γ (.all (.imp (number 0) (.mem 0 U.succ))) 144 :=
    f.left (fit (by omega))
  have u : Pf Γ ((number z).imp (.mem z U)) 146 :=
    (l.allE z).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap u nz) (by decide)

theorem beginAssignment (G : Ground Γ U) (paid : Order.closed n adjoinF ∈ Γ)
    (e : Pf Γ (empty z) 24) (nz : Pf Γ (number z) 512) (T τ h : Fin n) :
    Pf Γ (assignAt U T τ h z) 11000 := by
  refine pad (Lookup.openAdjoin (d:=10400) paid z z
    ((assignSize U T τ h z).trans (by decide)) ?_) (by decide)
  intro m Δ f j a k
  have t : Pf Δ (empty (f z)) 24 := carry j e
  have u := carry j (numLive G nz)
  have l := Lookup.adjoinLive (G.map j) u u k
  have p := markedStart (G.site.eq.map j) t k
  rw [assignMap]
  refine pad (assignIntro (d:=1016) l p (graphIntro (d:=1000) ?_)) (by decide)
  intro r Θ w v i b x _ _
  have t' : Pf Θ (empty (w (f z))) 24 := carry v t
  exact vacPoint ((G.map j).map v) (g:=w a) (carry v k) t' _ _ _ i b x

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
