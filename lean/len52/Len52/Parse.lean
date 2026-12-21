/-
  Len52.Parse — strict parsing of a polygon word, used by the `certify` executable.

  `Len52.letterCode` (Coloring.lean) maps every unknown character to `d`.  It is only applied to the two
  fixed literals of the development.  Coloring.lean is one of the sources of the executable that ran the
  computation, so it is kept byte for byte; input from files goes through `parseWord`, which rejects
  unknown characters.
-/
import Len52.Coloring

namespace Len52

/-- the letters e w n s u d as 0..5; `none` for any other character -/
def parseLetter : Char → Option Nat
  | 'e' => some 0 | 'w' => some 1 | 'n' => some 2 | 's' => some 3 | 'u' => some 4 | 'd' => some 5
  | _ => none

/-- the word written by a string, or `none` if the string has a character that is not a letter -/
def parseWord (s : String) : Option (List Nat) := s.toList.mapM parseLetter

theorem parseWord_w52 : parseWord "eeennuwwwwssseennwuueedddnnuuswsswdd" = some w52 := by
  decide +kernel

theorem parseWord_rejects : parseWord "eenx" = none := by decide +kernel

end Len52
