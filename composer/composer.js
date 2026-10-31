// Shared script of the SWI-Tinker query builders (G4+, nkt, ...).
//
// A page provides the markup (an input #seq, buttons in .symbols, the
// options, #query, #run, #copy, #examples) and calls
//
//   Composer.init({
//     tinker:   URL of SWI-Tinker,
//     query:    function () -> the Prolog query, as a string,
//     examples: [ { label, group (optional), apply: function () } ],
//     onChange: function (element) (optional), called before refreshing
//   });
//
// The query is passed to SWI-Tinker in the URL hash, compressed with
// lz-string (compressToEncodedURIComponent), as read by g4mic-share.js.
var Composer = (function () {
  "use strict";
  var cfg, seq, queryBox;

  function refresh() { queryBox.textContent = cfg.query(); }

  function insert(s) {
    var a = seq.selectionStart, b = seq.selectionEnd, v = seq.value;
    seq.value = v.slice(0, a) + s + v.slice(b);
    seq.focus();
    seq.selectionStart = seq.selectionEnd = a + s.length;
    refresh();
  }

  function link() {
    return cfg.tinker + "#" + LZString.compressToEncodedURIComponent(cfg.query());
  }

  function init(c) {
    cfg = c;
    seq = document.getElementById("seq");
    queryBox = document.getElementById("query");

    document.querySelectorAll(".symbols button").forEach(function (btn) {
      btn.addEventListener("click", function () { insert(btn.getAttribute("data-s")); });
    });
    document.querySelectorAll("input, select").forEach(function (el) {
      if (el.id === "examples") return;
      el.addEventListener(el.type === "text" ? "input" : "change", function () {
        if (cfg.onChange) cfg.onChange(el);
        refresh();
      });
    });
    seq.addEventListener("keydown", function (e) {
      if (e.key === "Enter") document.getElementById("run").click();
    });

    document.getElementById("run").addEventListener("click", function () {
      window.open(link(), "_blank");
    });
    document.getElementById("copy").addEventListener("click", function () {
      var q = cfg.query(), self = this, label = self.textContent;
      if (navigator.clipboard) navigator.clipboard.writeText(q).catch(function () {});
      self.textContent = "Copied";
      setTimeout(function () { self.textContent = label; }, 1200);
    });

    var sel = document.getElementById("examples"), groups = {};
    (cfg.examples || []).forEach(function (ex, i) {
      var parent = sel;
      if (ex.group) {
        if (!groups[ex.group]) {
          groups[ex.group] = document.createElement("optgroup");
          groups[ex.group].label = ex.group;
          sel.appendChild(groups[ex.group]);
        }
        parent = groups[ex.group];
      }
      var o = document.createElement("option");
      o.value = i; o.textContent = ex.label; parent.appendChild(o);
    });
    sel.addEventListener("change", function () {
      if (sel.value === "") return;
      cfg.examples[+sel.value].apply();
      sel.value = "";
      if (cfg.onChange) cfg.onChange(sel);
      refresh();
    });

    refresh();
  }

  return { init: init, refresh: refresh, link: link };
})();
