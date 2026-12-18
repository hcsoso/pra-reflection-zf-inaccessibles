import TimeTravelZF.BoundarySupplyContinuity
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


def afterDiagonal (ar : Term n) (eq : Proof Δ (.eq B (afterBirth k N p b c (tag i f e)))) :
    Proof Δ (Color.Checked.diagonal (Prefix.Check.paged ar k B)) := by
  have len := (Prefix.Check.countEq (Δ := Δ) ar k B).eqTrans ((mapOne (Machine.width k) eq).eqTrans
    ((widthAfter k N p b c i f e).eqTrans (newWidth k N p b c i f e).symmEq))
  have board := eq.eqTrans (afterEq k N p b c i f e)
  have graph := (mapOne .leftCode ((mapOne .rightCode board).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.left _ _)
  have diagram := (Prefix.Check.graphEq (Δ := Δ) ar k B).eqTrans
    (graph.eqTrans (Permanent.closeEq _ _ _ _))
  apply Color.Checked.build
  intro A y hy
  have diag := changeMem (mapOne .leftCode (PRA.under A diagram))
    (Grid.reflexive _ _ (replaceBound (PRA.under A len) (.refl _) hy))
  exact .conjIntro hy (.conjIntro hy (.conjIntro diag diag))

def pairDiagonal (step : Proof Δ (ChoiceBatch.switched k driver g i a)) :
    let row := here k driver g (.unary .succ i)
    Proof Δ (Color.Checked.diagonal (snapshot k row.log row.board)) := by
  let now := here k driver g i
  let N := (header g).budget
  let b := debit now.board
  let u := Series.body k N now.log b a 1
  let p := Series.logAt k N now.log b a 1
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight step)))
  exact afterDiagonal (k := k) (N := N) (p := p) (b := u) (c := .one) (i := a) (f := .one)
    (e := .binary (Machine.upperEdges k) u a) _ eq

def callAt (k : Nat) (driver : Program 3) (g i table pc F l log w deps ctx ann kids : Term n) :=
  let N := (header g).budget
  let now := here k driver g (.unary .succ i)
  let last := here k driver g (.unary .succ (.unary .succ i))
  let b := debit now.board
  let x := Series.handle k N now.log b .zero 0
  let z := Series.handle k N now.log b .zero 1
  let u := Prefix.Check.body k (Series.body k N now.log b .zero 1)
  let v := roof (time k N now.log b .zero 0) N (indices x)
  let mark := roof (time k N now.log b .zero 1) N (indices z)
  issued N table (snapshot k last.log last.board) log F x z x v mark u v pc l w deps ctx ann kids

def progressWidth (now : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (ok : Proof Δ (Ordinary.entry (here k driver g i).board h)) :
    Proof Δ (.eq (width k (debit (here k driver g (.unary .succ i)).board))
      (.unary .succ (width k (here k driver g i).board))) := by
  let b := (here k driver g i).board
  have plan := roofPlan (k := k) (Δ := Δ) (debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have step := Command.draw now cmd (Frame.paid (Ordinary.live ok)) plan
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight step)))
  exact (Frame.debitWidth _ _).eqTrans ((mapOne (Machine.width k) eq).eqTrans
    ((widthAfter _ _ _ _ _ _ _ _).eqTrans (mapOne .succ (Frame.debitWidth _ _))))

def issueAtCut (log deps ctx ann kids : Term n)
    (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)))
    (site : Proof Δ (Placement.part table pc (cutCell F ctx l R)))
    (funds : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board
      (cutCell F ctx l R)))
    (env : Proof Δ (Env.live (width k (here k driver g i).board) (Env.obj w))) :
    Proof Δ (callAt k driver g i table pc F l log w deps ctx ann kids) := by
  have done := ChoiceBatch.prepare now tick choose (.refl _) funds
  have reg := Proof.conjLeft (.conjRight done)
  have early := replaceBound (progressWidth now tick (.conjLeft funds)).symmEq (.refl _) (withinNext env)
  exact issuePair _ _ _ _ _ _ (.conjLeft (.conjRight reg)) (fromPrepared site done)
    (pairDiagonal (.conjLeft reg)) early

def extendedLog (k : Nat) (driver : Program 3) (g i pc F l log w deps ctx ann kids : Term n) :=
  let N := (header g).budget
  let now := here k driver g (.unary .succ i)
  let b := debit now.board
  let x := Series.handle k N now.log b .zero 0
  let z := Series.handle k N now.log b .zero 1
  let u := Prefix.Check.body k (Series.body k N now.log b .zero 1)
  let v := roof (time k N now.log b .zero 0) N (indices x)
  let mark := roof (time k N now.log b .zero 1) N (indices z)
  let note := Annotation.encode x z x v mark u v pc l w deps
  append log note (reference log F ctx ann kids)

def coexist (k : Nat) (driver : Program 3)
    (g i table pc F ctx l R log w deps ann kids f x t r W m : Term n) :=
  let j := Term.unary .succ (.unary .succ i)
  let test := Inputs.passes (n := n) (checkCode k (compile k driver))
  let b := (here k driver g i).board
  let cut := cutCell F ctx l R
  let next := extendedLog k driver g i pc F l log w deps ctx ann kids
  Formula.imp (atStep k driver g i table log f x t r W m)
    (.imp (test i g)
    (.imp (current k (compile k driver) g i)
    (.imp (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.imp (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.imp (Placement.part table pc cut)
    (.imp (SourceBudget.funds (header g).budget b cut)
    (.imp (Env.live (width k b) (Env.obj w))
      (.conj (test j g)
      (.conj (atCut k driver g i table pc F l R)
      (.conj (callAt k driver g i table pc F l log w deps ctx ann kids)
        (atStep k driver g j table next f x t r W m)))))))))))

def coexistProof (k : Nat) (driver : Program 3)
    (g i table pc F ctx l R log w deps ann kids f x t r W m : Term n) :
    Proof Δ (coexist k driver g i table pc F ctx l R log w deps ann kids f x t r W m) := by
  unfold coexist
  dsimp only
  repeat apply Proof.impIntro
  have all := acrossCut (k := k) (driver := driver) (g := g) (i := i) (table := table)
    (log := log) (f := f) (x := x) (t := t) (r := r) (w := W) (m := m)
    (pc := pc) (F := F) (ctx := ctx) (l := l) (R := R)
    (Δ := Env.live (width k (here k driver g i).board) (Env.obj w) ::
      SourceBudget.funds (header g).budget (here k driver g i).board (cutCell F ctx l R) ::
      Placement.part table pc (cutCell F ctx l R) ::
      .eq (inputAt k driver g (.unary .succ i)) (askPair .zero) ::
      .eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)) ::
      current k (compile k driver) g i ::
      Inputs.passes (checkCode k (compile k driver)) i g ::
      atStep k driver g i table log f x t r W m :: Δ)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
  exact .conjIntro (.conjLeft all) (.conjIntro (.conjLeft (.conjRight all))
    (.conjIntro (issueAtCut (R := R) log deps ctx ann kids
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))
    (extendLog _ (.conjRight (.conjRight all)))))

def coexistInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (coexist k driver
      (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10)
      (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact coexistProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
