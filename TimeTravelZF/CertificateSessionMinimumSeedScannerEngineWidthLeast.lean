import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineWidthRoot
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace Links
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open Carry (read wide number moveWide moveRead subRead subWide general exprPair wideEq)
open TreeScan.Travel.Inputs
open RootCut (four)
open Literal (terminalCheck)
variable {u l r : Term n}

open TupleCode (first rest stack run)
open GroupCode (rows down)
open Groups (state before backAt returning)
open Carry (exprMove equalFour)
variable {q : Term n}

namespace Trace
open ObjectWalk.DiagonalRead (accepts)


open Quote.Embed (render)
open ObjectWalk.DiagonalRead (widthTest openBinder)
open Script.Counter (block)

def bodyWidth (ctx : Proof Δ (envOk w g)) (d : Term n)
    (h : Row Δ w g (fits (render a) (number d))) (e : Proof Δ (.eq a b))
    (l : Quote.Link Δ w g x (render b)) :
    Row Δ w g (fits x (number d)) :=
  moveLink ctx (numeralOk _ _) (Quote.Embed.sym ctx l)
    (h.cast (moveFits (renderMove e) (.refl _)))

def argWidth (ctx : Proof Δ (envOk (.unary .succ d) g)) (ready : Proof Δ (Sequence.prepared d b c))
    (h : Row Δ (.unary .succ d) g (fits (render a) (number .one)))
    (e : Proof Δ (.eq a (.binary TupleCode.blocks d b))) :
    Row Δ (.unary .succ d) g (fits (render b) (number (.unary .succ d))) :=
  matrixTail ctx ready (h.cast (moveFits (renderMove e) (.refl _)))

def leastFit (x : Term n) : Proof Δ (accepts (.unary .succ x) (rendered (Quote.Embed.Least.symbol x))) := by
  let s := ZF.Omega.scoped_leastInductive (by decide : 0 < 1)
  let c : Clauses.Covers Δ (.unary .succ x) 1 (fun _ => x) := fun _ _ => withinSelf _
  have h := WidthScan.Compiler.render (Clauses.scope _ s c)
  exact change (mapOne (Source.render ZF.Bisimulation.templates)
    (Quote.Embed.Least.unfoldAt x).symmEq) h

def ground (ctx : Proof Δ (envOk w g)) (h : Proof Δ (accepts d a)) :
    Row Δ w g (fits (number a) (number d)) := by
  let v := Scan.slots d a
  let l := Quote.Embed.Arg.evaluate ctx v (.binary widthTest (.var 0) (.var 1))
  let r := Quote.Embed.Arg.evaluate ctx v .one
  simp only [Term.subst_binary] at l
  let e := Quote.cast l (.refl _) (mapOne Target.numerals h)
  rw [Term.subst_one] at r
  let t := Quote.chain ctx e (Quote.Embed.sym ctx r)
  exact (congrArg (Row Δ w g) (fitsEq (Quote.nums v) (.var 1) (.var 0))).mpr t.row

def least (ctx : Proof Δ (envOk w g)) (x : Term n) :
    Row Δ w g (fits (GroupCode.value (.unary EmbeddedCode.least x)) (number (.unary .succ x))) :=
  moveLink ctx (numeralOk _ _) (Quote.Embed.sym ctx (Quote.Embed.Least.endLink ctx x))
    (ground ctx (leastFit x))

end Trace
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
