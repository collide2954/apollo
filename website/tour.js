function selectTab(tabs, target) {
  for (const tab of tabs) {
    const active = tab === target;
    tab.classList.toggle("active", active);
    tab.setAttribute("aria-selected", String(active));
    tab.tabIndex = active ? 0 : -1;
    const panel = document.getElementById(tab.getAttribute("aria-controls"));
    if (panel) {
      panel.hidden = !active;
    }
  }
}

function openExample(event, key) {
  const select = document.getElementById("pg-preset");
  const playground = document.getElementById("playground");
  if (!select || !playground || ![...select.options].some((opt) => opt.value === key)) {
    return;
  }
  event.preventDefault();
  select.value = key;
  select.dispatchEvent(new Event("change"));
  window.history.replaceState(null, "", `?example=${key}#playground`);
  playground.scrollIntoView({ behavior: "smooth" });
}

function initTour() {
  const tabs = [...document.querySelectorAll(".tour-tab")];
  tabs.forEach((tab, index) => {
    tab.tabIndex = index === 0 ? 0 : -1;
    tab.addEventListener("click", () => selectTab(tabs, tab));
    tab.addEventListener("keydown", (event) => {
      const step = { ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1 }[event.key];
      if (step === undefined) {
        return;
      }
      event.preventDefault();
      const next = tabs[(index + step + tabs.length) % tabs.length];
      selectTab(tabs, next);
      next.focus();
    });
  });
  for (const link of document.querySelectorAll("[data-example]")) {
    link.addEventListener("click", (event) => openExample(event, link.dataset.example));
  }
}

if (document.readyState === "loading") {
  document.addEventListener("DOMContentLoaded", initTour);
} else {
  initTour();
}
