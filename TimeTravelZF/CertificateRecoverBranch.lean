import TimeTravelZF.CertificateRecoverLast

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Maximal
open Program PRLogic PRA Scan Assembly HistoryInduction Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w b a : Term n}
variable (L : Language) (G : Template.Ambient Δ w)
variable (h : Proof Δ (expression w b)) (p : Proof Δ (well (.unary .succ w) a))

def inside (b a : Term n) :=
  cons (finalRow L b a) (outerCtx (cons (maximal L b a) (G.tail 0)))

def branch (h : Proof Δ (expression w b)) (p : Proof Δ (well (.unary .succ w) a)) :
    Template.Ambient Δ (.unary .succ w) :=
  ((G.push (exOk (finalOk L h p))).up).push (finalOk L h p)

include h p in
def insideOk : Proof Δ (envOk (.unary .succ w) (inside L G b a)) :=
  extendEnv (finalOk L h p) (Template.shifted (G.push (exOk (finalOk L h p))))

include h p in
def last : Template.Row Δ (.unary .succ w) (inside L G b a) (finalRow L b a) :=
  ⟨_,premise (Template.shifted (G.push (exOk (finalOk L h p)))) (finalOk L h p)⟩

include h p in
def saved : Template.Row Δ (.unary .succ w) (inside L G b a) a := by
  have u := leftRow (insideOk L G h p) (memberOk L h p) (last L G h p).check
  let r : Template.Row Δ (.unary .succ w) (inside L G b a) (memberAt L b a) := ⟨_,u⟩
  exact ⟨_,rightRow (insideOk L G h p) p (r.cast (memberEq L b a)).check⟩

include h p in
def stopped : Template.Row Δ (.unary .succ w) (inside L G b a) (Assembly.neg (extension L b a)) :=
  Template.Row.cast ⟨_,rightRow (insideOk L G h p) (negOk (furtherOk L h p)) (last L G h p).check⟩
    (Template.pairMove 3 (furtherEq L b a) (.refl bottom))

include h p in
def escape (bad : Template.Row Δ (.unary .succ w) (inside L G b a) bottom) :
    Template.Row Δ w (G.tail 0) (Assembly.neg (maximal L b a)) := by
  have u := exOk (finalOk L h p)
  have v := premise (G.valid 0) u
  let r := bad.cast (Walk.Action.falsum .shift .zero).symmEq
  have q := casesRow (extendEnv u (G.valid 0)) (bottomOk w) v r.check
  exact ⟨_,introArithmetic (G.valid 0) u (bottomOk w) q⟩

end TimeTravelZF.Arithmetic.Certificate.Maximal
