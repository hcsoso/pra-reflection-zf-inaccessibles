import TimeTravelZF.BoundaryTableNestedLabels
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

/-- This extra tape is computed from the actual controller run. A request
carries the label of the first birth in its payload. Roof births carry zero. -/
def data (w c y : Term n) :=
  pair (Support.Check.Origin.label c (Env.obj w)) y

/-- Only the bank seed and numbered row commands may create labels
with tags two and three. An insertion supplies either no origin or
a tag-one origin, even if the controller input is malformed. -/
def safeLabel (y : Term n) := Term.ternary .ifZero y .zero (tagTerm 1 (tl y))

def originLabel (eq : Proof Δ (.eq y (Support.Check.Origin.label c x))) :
    Proof Δ (.eq (safeLabel y) (Support.Check.Origin.label c x)) :=
  (selectLive _ _ (liveEq eq.symmEq (nodeLive _ _))).eqTrans
    (mapTwo .nodeCode (.refl _) ((Ledger.tailEqOf eq).eqTrans (tailEq _ _)))

def labelAt (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :=
  safeLabel (fst (snd (snd (snd (saved k init emit decide g i)))))

def padStep : Program 3 :=
  Arithmetic.Program.Batch.extend.apply₂ (nodeCode.apply₂ (.zero 3) (.zero 3)) (.proj 1)

def blanks (labels i : Term n) := Term.binary (.recNat (.proj 0) padStep) i labels

def noBlanks (labels : Term n) : Proof Δ (.eq (blanks labels .zero) labels) :=
  (recBase labels _ _).eqTrans (.equation (.proj 0 _))

def addBlank (labels i : Term n) :
    Proof Δ (.eq (blanks labels (.unary .succ i)) (Travel.snoc (blanks labels i) .zero)) := by
  let ys := Generate.triple i (blanks labels i) labels
  have z : Proof Δ (.eq (.app (.zero 3) ys) .zero) := .equation (.zero ys)
  exact (recStep i labels _ _).eqTrans (binaryComp Arithmetic.Program.Batch.extend _ (.proj 1) ys
    (binaryComp .nodeCode _ _ ys z z) (.equation (.proj 1 ys)))

def next (k : Nat) (init : Program 1) (emit decide : Program 3) (i labels g : Term n) :=
  let pol := strategy k init emit decide
  let p := (Batch.Mixed.now k pol g i).log
  let q := (Batch.Mixed.now k pol g (.unary .succ i)).log
  let z := Batch.Mixed.action k pol g i
  Term.ternary .ifZero (fst z)
    (.ternary .ifZero (fst (snd z)) (extend labels p q)
      (Prefix.tags labels (snd (snd (snd z)))))
    (.ternary .ifZero (.unary .pred (fst z))
      (padLabels (Travel.snoc labels (labelAt k init emit decide g i)) 2)
      (blanks labels (.unary .succ (.unary .succ (snd z)))))

def seedTags : Term n := BankSeed.pad BankSeed.labels 4

/-- The controller is total on arbitrary headers. On a genuine opening
the third page records the insert and the other six are roofs. -/
def prepareTags (p : Term n) :=
  Term.ternary .ifZero (.binary .sub (size p) (size seedTags))
    (.ternary .ifZero (.binary .sub (size seedTags) (size p)) seedTags p) p

def seeded (eq : Proof Δ (.eq (size p) (size seedTags))) :
    Proof Δ (.eq (prepareTags p) seedTags) :=
  (selectZero _ _ ((mapTwo .sub eq (.refl _)).eqTrans (diffSelf _))).eqTrans
    (selectZero _ _ ((mapTwo .sub (.refl _) eq).eqTrans (diffSelf _)))

def initializeSize (p : Term n) : Proof Δ (.eq (size (prepareTags p)) (size p)) := by
  let A := Formula.eq (.binary .sub (size p) (size seedTags)) .zero
  let B := Formula.eq (.binary .sub (size seedTags) (size p)) .zero
  refine Orient.split A ?_ (mapOne Lists.size (selectLive _ _ (.logical (.premise .zero))))
  refine Orient.split B ?_ ?_
  · have h : Proof (B :: A :: Δ) (.eq (size p) (size seedTags)) :=
      bothSubZero (.logical (.premise (.succ .zero))) assumeEq
    exact (mapOne Lists.size (seeded h)).eqTrans h.symmEq
  · exact mapOne Lists.size ((selectZero _ _ (.logical (.premise (.succ .zero)))).eqTrans
      (selectLive _ _ (.logical (.premise .zero))))

def initial (k : Nat) (policy : Program 3) (g : Term n) :=
  prepareTags (Batch.Mixed.now k policy g .zero).log

def baseCode (k : Nat) (policy : Program 3) : Program 1 :=
  Inputs.Test.term (initial k policy (.var 0))

def stepCode (k : Nat) (init : Program 1) (emit decide : Program 3) : Program 3 :=
  Inputs.Test.term (next k init emit decide (.var 0) (.var 1) (.var 2))

def tape (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :=
  Term.binary (.recNat (baseCode k (strategy k init emit decide)) (stepCode k init emit decide)) i g

def startTape (k : Nat) (init : Program 1) (emit decide : Program 3) (g : Term n) :
    Proof Δ (.eq (tape k init emit decide g .zero) (initial k (strategy k init emit decide) g)) := by
  let ys : Fin 1 → Term n := Fin.cases g Fin.elim0
  have eq : (initial k (strategy k init emit decide) (.var 0)).subst ys =
      initial k (strategy k init emit decide) g := by
    simp only [initial,prepareTags,Travel.size,seedTags,BankSeed.pad,BankSeed.labels,BankSeed.blanks,
      savedPage,Ledger.bank,tagTerm,Term.numeral,Term.subst_ternary,Batch.Mixed.now,Batch.Mixed.reg,Generate.decode,fst,Term.subst_unary,
      Term.subst_binary,Term.subst_zero,Term.subst]
    all_goals rfl
  exact (recBase g _ _).eqTrans (eq ▸ Inputs.Test.termEq ys (initial k (strategy k init emit decide) (.var 0)))

def advanceTape (e : Proof Δ (.eq (tape k init emit decide g i) labels)) :
    Proof Δ (.eq (tape k init emit decide g (.unary .succ i))
      (next k init emit decide i labels g)) := by
  let ys := Generate.triple i labels g
  have eq : (next k init emit decide (.var 0) (.var 1) (.var 2)).subst ys =
      next k init emit decide i labels g := by
    simp only [next,Prefix.tags,Prefix.table,blanks,extend,padLabels,Travel.snoc,TreeScan.push,labelAt,safeLabel,tl,tagTerm,Term.numeral,saved,run,
      Batch.Mixed.action,Batch.Mixed.now,Batch.Mixed.reg,Generate.decode,Travel.size,fst,snd,
      Term.subst_unary,Term.subst_binary,Term.subst_ternary,Term.subst_zero,Term.subst]
    all_goals rfl
  have h := Inputs.Test.termEq (Δ := Δ) ys (next k init emit decide (.var 0) (.var 1) (.var 2))
  rw [eq] at h
  exact (recStep i g _ _).eqTrans
    ((mapThree (stepCode k init emit decide) (.refl _) e (.refl _)).eqTrans h)

def advancePlain (e : Proof Δ (.eq (tape k init emit decide g i) labels))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k (strategy k init emit decide) g i) (Batch.Mixed.original t))) :
    let pol := strategy k init emit decide
    Proof Δ (.eq (tape k init emit decide g (.unary .succ i))
      (extend labels (Batch.Mixed.now k pol g i).log (Batch.Mixed.now k pol g (.unary .succ i)).log)) :=
  (advanceTape e).eqTrans ((selectZero _ _ (leftField cmd)).eqTrans
    (selectZero _ _ (leftField (rightField cmd))))

def advanceRow (e : Proof Δ (.eq (tape k init emit decide g i) labels))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k (strategy k init emit decide) g i)
      (Batch.Mixed.numeralRow x j))) :
    Proof Δ (.eq (tape k init emit decide g (.unary .succ i)) (Prefix.tags labels j)) := by
  have key := leftField (rightField cmd)
  have arg := rightField (rightField (rightField cmd))
  exact (advanceTape e).eqTrans ((selectZero _ _ (leftField cmd)).eqTrans
    ((mapThree .ifZero key (.refl _) (mapTwo Prefix.build (mapOne .succ arg) (.refl labels))).eqTrans
      (succBranch _ _ _)))

def advanceInsert (e : Proof Δ (.eq (tape k init emit decide g i) labels))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k (strategy k init emit decide) g i) (Batch.Mixed.requestInsert x)))
    (q : Proof Δ (.eq (saved k init emit decide g i) (Block.beginWith k g x p b (data w c y)))) :
    Proof Δ (.eq (tape k init emit decide g (.unary .succ i))
      (padLabels (Travel.snoc labels (Support.Check.Origin.label c (Env.obj w))) 2)) := by
  have live : Proof Δ (nonzeroTerm (fst (Batch.Mixed.action k (strategy k init emit decide) g i))) :=
    .impIntro (.impElim (.succNotZero _) ((PRA.under _ (leftField cmd)).symmEq.eqTrans assumeEq))
  have tag := originLabel (leftField (rightField (rightField (rightField q))))
  have add := mapTwo Arithmetic.Program.Batch.extend (mapTwo .nodeCode tag (Proof.refl .zero)) (Proof.refl labels)
  have pad (d : Nat) : Proof Δ (.eq (padLabels (Travel.snoc labels (labelAt k init emit decide g i)) d)
      (padLabels (Travel.snoc labels (Support.Check.Origin.label c (Env.obj w))) d)) := by
    induction d with
    | zero => exact add
    | succ d ih => exact mapTwo Arithmetic.Program.Batch.extend (.refl _) ih
  have first := (mapOne .pred (leftField cmd)).eqTrans (predSucc .zero)
  exact (advanceTape e).eqTrans ((selectLive _ _ live).eqTrans
    ((selectZero _ _ first).eqTrans (pad 2)))

def advanceRoofs (e : Proof Δ (.eq (tape k init emit decide g i) labels))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k (strategy k init emit decide) g i) (Batch.Mixed.requestRoofs x))) :
    Proof Δ (.eq (tape k init emit decide g (.unary .succ i))
      (blanks labels (.unary .succ (.unary .succ x)))) := by
  have tag := leftField cmd
  have nextTag := (mapOne .pred tag).eqTrans (predSucc .one)
  have len := mapOne .succ (mapOne .succ (rightField cmd))
  exact (advanceTape e).eqTrans ((mapThree .ifZero tag (.refl _) (.refl _)).eqTrans
    ((succBranch _ _ _).eqTrans ((mapThree .ifZero nextTag (.refl _)
      (mapTwo (.recNat (.proj 0) padStep) len (.refl labels))).eqTrans (succBranch _ _ _))))

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
