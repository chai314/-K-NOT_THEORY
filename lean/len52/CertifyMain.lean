import Len52.Parse

/-- usage: certify FILE...  — reads words (letters e w n s u d, one per line) and runs the verified
    `Len52.colorCheck` on each; prints `FAIL <word>` for every failure and a summary line.
    A line with a character other than e w n s u d is reported as `BAD <line>`.  Exit status 0 if and
    only if there is no failure and no bad line. -/
def main (files : List String) : IO UInt32 := do
  let mut total := 0
  let mut fails := 0
  let mut bad := 0
  for f in files do
    let s ← IO.FS.readFile f
    for line in s.splitOn "\n" do
      let t := line.trim
      if t.isEmpty then continue
      total := total + 1
      match Len52.parseWord t with
      | none =>
        bad := bad + 1
        IO.println s!"BAD {t}"
      | some w =>
        if !(Len52.colorCheck w) then
          fails := fails + 1
          IO.println s!"FAIL {t}"
  IO.println s!"certify: words={total} pass={total - fails - bad} fail={fails} bad={bad}"
  return (if fails == 0 && bad == 0 then 0 else 1)
